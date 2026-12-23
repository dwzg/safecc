// Constant-velocity Kalman filter for a 2-D track, single precision, with an
// innovation gate that rejects outliers.  Matrices are small structs passed
// by value; the reported figures are quantised far above rounding error.

#include <float.h>
#include <stdbool.h>
#include <stdint.h>

#define DIM 4   // x, y, vx, vy
#define OBS 2

typedef struct { float m[DIM][DIM]; } Mat4;
typedef struct { float m[OBS][OBS]; } Mat2;
typedef struct { float m[DIM][OBS]; } Mat42;
typedef struct { float v[DIM]; } Vec4;
typedef struct { float x, y; } Vec2;

static Mat4 mat4_mul(Mat4 a, Mat4 b)
{
    Mat4 r;
    for (int i = 0; i < DIM; i++)
        for (int j = 0; j < DIM; j++) {
            float s = 0.0f;
            for (int k = 0; k < DIM; k++)
                s += a.m[i][k] * b.m[k][j];
            r.m[i][j] = s;
        }
    return r;
}

static Mat4 mat4_transpose(Mat4 a)
{
    Mat4 r;
    for (int i = 0; i < DIM; i++)
        for (int j = 0; j < DIM; j++)
            r.m[j][i] = a.m[i][j];
    return r;
}

static Mat4 mat4_add(Mat4 a, Mat4 b)
{
    for (int i = 0; i < DIM; i++)
        for (int j = 0; j < DIM; j++)
            a.m[i][j] += b.m[i][j];
    return a;
}

static Vec4 mat4_apply(Mat4 a, Vec4 x)
{
    Vec4 r = { { 0 } };
    for (int i = 0; i < DIM; i++)
        for (int j = 0; j < DIM; j++)
            r.v[i] += a.m[i][j] * x.v[j];
    return r;
}

static bool mat2_invert(Mat2 a, Mat2 *out)
{
    const float det = a.m[0][0] * a.m[1][1] - a.m[0][1] * a.m[1][0];
    if (det < FLT_EPSILON && det > -FLT_EPSILON)
        return false;
    out->m[0][0] = a.m[1][1] / det;
    out->m[1][1] = a.m[0][0] / det;
    out->m[0][1] = -a.m[0][1] / det;
    out->m[1][0] = -a.m[1][0] / det;
    return true;
}

typedef struct {
    Vec4 x;             // state
    Mat4 p;             // covariance
    float accel_noise;  // spectral density of the process noise
    float meas_noise;   // variance of a position measurement
    float gate;         // squared Mahalanobis distance
    int misses;
} Tracker;

typedef enum { UPDATE_OK, UPDATE_REJECTED, UPDATE_SINGULAR } UpdateResult;

static void tracker_init(Tracker *t, Vec2 first, float accel_noise, float meas_noise)
{
    *t = (Tracker){
        .x = { { first.x, first.y, 0.0f, 0.0f } },
        .accel_noise = accel_noise,
        .meas_noise = meas_noise,
        .gate = 13.8f,          // 99.9 % for two degrees of freedom
    };
    t->p.m[0][0] = t->p.m[1][1] = meas_noise;
    t->p.m[2][2] = t->p.m[3][3] = 100.0f;
}

static void tracker_predict(Tracker *t, float dt)
{
    const float q = t->accel_noise;
    const float q11 = q * dt * dt * dt / 3.0f, q12 = q * dt * dt / 2.0f, q22 = q * dt;
    const Mat4 f = { {
        { 1, 0, dt, 0 },
        { 0, 1, 0, dt },
        { 0, 0, 1, 0 },
        { 0, 0, 0, 1 },
    } };
    const Mat4 noise = { {
        { q11, 0, q12, 0 },
        { 0, q11, 0, q12 },
        { q12, 0, q22, 0 },
        { 0, q12, 0, q22 },
    } };
    t->x = mat4_apply(f, t->x);
    t->p = mat4_add(mat4_mul(mat4_mul(f, t->p), mat4_transpose(f)), noise);
}

// The measurement matrix picks the position, so H P H' is a block of P.
static UpdateResult tracker_update(Tracker *t, Vec2 z)
{
    Mat2 s, si;
    for (int i = 0; i < OBS; i++)
        for (int j = 0; j < OBS; j++)
            s.m[i][j] = t->p.m[i][j] + (i == j ? t->meas_noise : 0.0f);
    if (!mat2_invert(s, &si))
        return UPDATE_SINGULAR;

    const float r[OBS] = { z.x - t->x.v[0], z.y - t->x.v[1] };
    float d2 = 0.0f;
    for (int i = 0; i < OBS; i++)
        for (int j = 0; j < OBS; j++)
            d2 += r[i] * si.m[i][j] * r[j];
    if (d2 > t->gate) {
        t->misses++;
        return UPDATE_REJECTED;
    }

    Mat42 k;
    for (int i = 0; i < DIM; i++)
        for (int j = 0; j < OBS; j++)
            k.m[i][j] = t->p.m[i][0] * si.m[0][j] + t->p.m[i][1] * si.m[1][j];
    for (int i = 0; i < DIM; i++)
        t->x.v[i] += k.m[i][0] * r[0] + k.m[i][1] * r[1];

    // Joseph form keeps the covariance symmetric and positive
    Mat4 a = { { { 0 } } }, krk;
    for (int i = 0; i < DIM; i++) {
        a.m[i][i] = 1.0f;
        for (int j = 0; j < OBS; j++)
            a.m[i][j] -= k.m[i][j];
        for (int j = 0; j < DIM; j++)
            krk.m[i][j] = t->meas_noise * (k.m[i][0] * k.m[j][0] + k.m[i][1] * k.m[j][1]);
    }
    t->p = mat4_add(mat4_mul(mat4_mul(a, t->p), mat4_transpose(a)), krk);
    t->misses = 0;
    return UPDATE_OK;
}

// ---------------------------------------------------------------------------

static uint32_t rng_state = 1u;

// Sum of uniform numbers, near enough to a unit normal variate.
static float gauss(void)
{
    int32_t sum = 0;
    for (int i = 0; i < 12; i++) {
        rng_state = rng_state * 48271u % 2147483647u;
        sum += (int32_t)(rng_state >> 11 & 1023) - 512;
    }
    return (float)(sum + 6) / 1024.0f;
}

static float square(float v) { return v * v; }

static bool covariance_is_sane(const Tracker *t)
{
    for (int i = 0; i < DIM; i++) {
        if (!(t->p.m[i][i] > 0.0f))
            return false;
        for (int j = 0; j < i; j++) {
            float d = t->p.m[i][j] - t->p.m[j][i];
            if (d > 1e-3f || d < -1e-3f)
                return false;
        }
    }
    return true;
}

int main(void)
{
    enum { STEPS = 200 };
    const float dt = 0.1f, sigma = 0.5f;
    Tracker t = { .misses = 0 };
    Vec2 pos = { 0.0f, 0.0f }, vel = { 5.0f, 1.0f };
    float raw_err = 0.0f, est_err = 0.0f;
    int rejected = 0, wrong = 0;
    uint32_t h = 0;

    for (int n = 0; n < STEPS; n++) {
        // a straight run, then a gentle turn
        if (n >= 100) {
            const float turn = 0.05f;
            vel = (Vec2){ vel.x - turn * vel.y, vel.y + turn * vel.x };
        }
        pos.x += vel.x * dt;
        pos.y += vel.y * dt;

        Vec2 z = { pos.x, pos.y };
        z.x += sigma * gauss();
        z.y += sigma * gauss();
        const bool outlier = n > 20 && n % 37 == 0;
        if (outlier)
            z.y += 25.0f;

        if (n == 0) {
            tracker_init(&t, z, 4.0f, sigma * sigma);
            continue;
        }
        tracker_predict(&t, dt);
        const UpdateResult res = tracker_update(&t, z);
        if (res == UPDATE_SINGULAR || !covariance_is_sane(&t))
            return 1;
        rejected += res == UPDATE_REJECTED;
        wrong += (res == UPDATE_REJECTED) != outlier;
        if (n >= 20 && !outlier) {
            raw_err += square(z.x - pos.x) + square(z.y - pos.y);
            est_err += square(t.x.v[0] - pos.x) + square(t.x.v[1] - pos.y);
        }
        if (n % 40 == 39) {
            // whole metres plus an offset that keeps clear of the rounding edge
            h = h * 211 + (uint32_t)(int32_t)(t.x.v[0] * 2.0f + 1000.0f);
            h = h * 211 + (uint32_t)(int32_t)(t.x.v[1] * 2.0f + 1000.0f);
        }
    }

    if (rejected != 5 || wrong != 0)
        return 2;
    if (est_err > 0.6f * raw_err)       // filtering has to pay off
        return 3;
    // the predicted position variance settles to the steady state
    const int sd = (int)(t.p.m[0][0] * 1000.0f);
    if (sd < 20 || sd > 200 || t.misses != 0)
        return 4;
    Mat2 singular = { { { 1.0f, 2.0f }, { 2.0f, 4.0f } } }, inv;
    if (mat2_invert(singular, &inv))
        return 5;
    h = h * 211 + (uint32_t)(int)(est_err / raw_err * 40.0f);
    h = h * 211 + (uint32_t)(sd / 5);
    return 6 + (int)(h % 244u);
}
