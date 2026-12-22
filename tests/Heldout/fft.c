/*
 * In-place radix-2 FFT on 64 complex samples.  Twiddle factors come from a
 * Taylor-series sine.  Checks a two-tone signal, the inverse transform,
 * Parseval's identity and a fast convolution against the direct one.
 */
#include <stddef.h>

#define LOG2N 6
#define N     (1 << LOG2N)

static const double PI = 3.14159265358979323846;

typedef struct { double re, im; } cplx;

static inline cplx c_add(cplx a, cplx b) { return (cplx){ a.re + b.re, a.im + b.im }; }
static inline cplx c_sub(cplx a, cplx b) { return (cplx){ a.re - b.re, a.im - b.im }; }
static inline cplx c_mul(cplx a, cplx b)
{
    return (cplx){ a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re };
}
static inline double c_norm2(cplx a) { return a.re * a.re + a.im * a.im; }

static double my_sin(double x)
{
    double term, sum;

    while (x > PI)
        x -= 2 * PI;
    while (x < -PI)
        x += 2 * PI;
    if (x > PI / 2)
        x = PI - x;
    else if (x < -PI / 2)
        x = -PI - x;

    term = sum = x;
    for (int k = 1; k < 12; k++) {
        term *= -x * x / ((2 * k) * (2 * k + 1));
        sum += term;
    }
    return sum;
}

static double my_cos(double x) { return my_sin(x + PI / 2); }

static unsigned bit_reverse(unsigned v, int bits)
{
    unsigned r = 0;
    while (bits--) {
        r = r << 1 | (v & 1);
        v >>= 1;
    }
    return r;
}

static void fft(cplx *x, int inverse)
{
    for (unsigned i = 0; i < N; i++) {
        unsigned j = bit_reverse(i, LOG2N);
        if (i < j) {
            cplx t = x[i];
            x[i] = x[j];
            x[j] = t;
        }
    }

    for (int len = 2; len <= N; len <<= 1) {
        double ang = (inverse ? 2 : -2) * PI / len;
        for (int k = 0; k < len / 2; k++) {
            cplx w = { my_cos(ang * k), my_sin(ang * k) };
            for (int i = k; i < N; i += len) {
                cplx u = x[i];
                cplx v = c_mul(x[i + len / 2], w);
                x[i] = c_add(u, v);
                x[i + len / 2] = c_sub(u, v);
            }
        }
    }

    if (inverse)
        for (int i = 0; i < N; i++) {
            x[i].re /= N;
            x[i].im /= N;
        }
}

static int close_to(double a, double b)
{
    double d = a - b;
    return d < 1e-9 && d > -1e-9;
}

static int test_convolution(void)
{
    static const int a[] = { 1, 2, 3, 4, 5 }, b[] = { 2, -1, 0, 7 };
    int direct[8] = { 0 };
    cplx fa[N] = { { 0, 0 } }, fb[N] = { { 0, 0 } };

    for (int i = 0; i < 5; i++) {
        fa[i].re = a[i];
        for (int j = 0; j < 4; j++)
            direct[i + j] += a[i] * b[j];
    }
    for (int j = 0; j < 4; j++)
        fb[j].re = b[j];

    fft(fa, 0);
    fft(fb, 0);
    for (int i = 0; i < N; i++)
        fa[i] = c_mul(fa[i], fb[i]);
    fft(fa, 1);

    int sum = 0;
    for (int i = 0; i < 8; i++) {
        if (!close_to(fa[i].re, direct[i]) || !close_to(fa[i].im, 0))
            return -1;
        sum += direct[i] * (i + 1);
    }
    return sum;
}

int main(void)
{
    cplx x[N], orig[N];
    double time_energy = 0, freq_energy = 0;

    if (!close_to(my_sin(PI / 6), 0.5) || !close_to(my_cos(-PI / 3), 0.5))
        return 1;

    for (int i = 0; i < N; i++) {
        double t = 2 * PI * i / N;
        orig[i].re = 3 * my_cos(5 * t) + my_sin(12 * t) + 0.25;
        orig[i].im = 0;
        x[i] = orig[i];
        time_energy += c_norm2(x[i]);
    }

    fft(x, 0);
    int peaks = 0;
    for (int i = 0; i < N; i++) {
        freq_energy += c_norm2(x[i]);
        if (c_norm2(x[i]) > 1e-6)
            peaks = peaks * 3 + i;
    }
    if (!close_to(time_energy, freq_energy / N))
        return 2;
    if (!close_to(x[0].re, 16) || !close_to(x[5].re, 96) || !close_to(x[N - 12].im, 32))
        return 3;

    fft(x, 1);
    for (int i = 0; i < N; i++)
        if (!close_to(x[i].re, orig[i].re) || !close_to(x[i].im, 0))
            return 4;

    int conv = test_convolution();
    if (conv < 0)
        return 5;
    return (peaks + conv) % 120 + 6;
}
