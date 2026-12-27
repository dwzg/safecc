/* Leapfrog (kick-drift-kick) for the Sun, Jupiter, Saturn and a comet.
   Units: AU, years, solar masses, so G = 4 pi^2. */
#include <stddef.h>

#define N 4
#define DIM 3

static const double PI = 3.14159265358979323846;

struct body { double m, x[DIM], v[DIM], a[DIM]; };

static double root(double x)
{
    double r = x > 1 ? x : 1;
    for (int i = 0; i < 60; i++) r = 0.5 * (r + x / r);
    return r;
}

static double separation(const struct body *p, const struct body *q, double d[DIM])
{
    double r2 = 0;
    for (int k = 0; k < DIM; k++) { d[k] = q->x[k] - p->x[k]; r2 += d[k] * d[k]; }
    return root(r2);
}

static void accelerations(struct body *b, double G)
{
    double d[DIM];
    for (int i = 0; i < N; i++)
        for (int k = 0; k < DIM; k++) b[i].a[k] = 0;
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) {
            double r = separation(&b[i], &b[j], d), f = G / (r * r * r);
            for (int k = 0; k < DIM; k++) {
                b[i].a[k] += f * b[j].m * d[k];
                b[j].a[k] -= f * b[i].m * d[k];
            }
        }
}

static double energy(const struct body *b, double G)
{
    double e = 0, d[DIM];
    for (int i = 0; i < N; i++) {
        for (int k = 0; k < DIM; k++) e += 0.5 * b[i].m * b[i].v[k] * b[i].v[k];
        for (int j = i + 1; j < N; j++) e -= G * b[i].m * b[j].m / separation(&b[i], &b[j], d);
    }
    return e;
}

int main(void)
{
    const double G = 4 * PI * PI, dt = 0.01;
    struct body b[N] = {
        { .m = 1.0 },
        { .m = 9.5e-4, .x = { 5.2, 0, 0 },    .v = { 0, 2.755, 0 } },
        { .m = 2.9e-4, .x = { 0, 9.58, 0 },   .v = { -2.03, 0, 0.05 } },
        { .m = 1e-9,   .x = { 0, -3.0, 0.5 }, .v = { 3.0, 0, 0.3 } },
    };
    double e0, drift = 0, prev_y = 0;
    int step, orbits = 0;

    for (int k = 0; k < DIM; k++) {                 /* total momentum zero */
        double p = 0;
        for (int i = 1; i < N; i++) p += b[i].m * b[i].v[k];
        b[0].v[k] = -p / b[0].m;
    }
    accelerations(b, G);
    e0 = energy(b, G);
    for (step = 0; step < 6000; step++) {           /* 60 years */
        for (int i = 0; i < N; i++)
            for (int k = 0; k < DIM; k++) {
                b[i].v[k] += 0.5 * dt * b[i].a[k];
                b[i].x[k] += dt * b[i].v[k];
            }
        accelerations(b, G);
        for (int i = 0; i < N; i++)
            for (int k = 0; k < DIM; k++) b[i].v[k] += 0.5 * dt * b[i].a[k];

        double y = b[1].x[1] - b[0].x[1], err = (energy(b, G) - e0) / e0;
        if (prev_y < 0 && y >= 0) orbits++;         /* Jupiter: 11.9 years */
        prev_y = y;
        if (err < 0) err = -err;
        if (err > drift) drift = err;
    }
    if (drift > 1e-4) return 1;

    double d[DIM], comet = separation(&b[0], &b[3], d), saturn = separation(&b[0], &b[2], d);
    return orbits * 30 + (int)(saturn * 4) + (int)(comet * 8);
}
