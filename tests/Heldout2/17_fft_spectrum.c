/*
 * fft_spectrum.c
 *
 * Radix-2 decimation-in-time FFT in double precision, Hann window, power
 * spectrum, peak detection with parabolic interpolation, and convolution
 * through the frequency domain.
 *
 * Results are only used after rounding to a precision far coarser than the
 * accumulated error.
 */

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

#define PI 3.14159265358979323846

typedef struct { double re, im; } cplx;

static cplx c_add(cplx a, cplx b) { cplx r = { a.re + b.re, a.im + b.im }; return r; }
static cplx c_sub(cplx a, cplx b) { cplx r = { a.re - b.re, a.im - b.im }; return r; }
static cplx c_mul(cplx a, cplx b)
{
    cplx r;
    r.re = a.re * b.re - a.im * b.im;
    r.im = a.re * b.im + a.im * b.re;
    return r;
}

/* ---- elementary functions ---------------------------------------------- */

/* Taylor series after reduction to [-pi/4, pi/4] */
static double poly_sin(double x)
{
    double x2 = x * x, term = x, sum = x;
    int k;
    for (k = 3; k <= 19; k += 2) {
        term *= -x2 / (double)((k - 1) * k);
        sum += term;
    }
    return sum;
}

static double poly_cos(double x)
{
    double x2 = x * x, term = 1.0, sum = 1.0;
    int k;
    for (k = 2; k <= 20; k += 2) {
        term *= -x2 / (double)((k - 1) * k);
        sum += term;
    }
    return sum;
}

static double my_sin(double x)
{
    double q = x / (PI / 2);
    long n = (long)(q < 0 ? q - 0.5 : q + 0.5);
    double r = x - (double)n * (PI / 2);
    switch ((int)(((n % 4) + 4) % 4)) {
    case 0:  return poly_sin(r);
    case 1:  return poly_cos(r);
    case 2:  return -poly_sin(r);
    default: return -poly_cos(r);
    }
}

static double my_cos(double x) { return my_sin(x + PI / 2); }

static double my_sqrt(double v)
{
    double x;
    int i;
    if (v <= 0)
        return 0;
    x = v > 1 ? v : 1;
    for (i = 0; i < 60; i++) {
        double y = 0.5 * (x + v / x);
        if (y >= x)
            break;
        x = y;
    }
    return x;
}

static double my_fabs(double x) { return x < 0 ? -x : x; }

/* ---- FFT ----------------------------------------------------------------- */

#define MAX_LOG2 9
#define MAX_N    (1 << MAX_LOG2)

struct fft_plan {
    int   n, log2n;
    cplx  twiddle[MAX_N / 2];
    short reversed[MAX_N];
};

static bool fft_plan_init(struct fft_plan *p, int n)
{
    int i, b;

    for (b = 0; (1 << b) < n; b++)
        ;
    if ((1 << b) != n || b > MAX_LOG2)
        return false;
    p->n = n;
    p->log2n = b;
    for (i = 0; i < n / 2; i++) {
        p->twiddle[i].re = my_cos(-2 * PI * i / n);
        p->twiddle[i].im = my_sin(-2 * PI * i / n);
    }
    p->reversed[0] = 0;
    for (i = 1; i < n; i++)
        p->reversed[i] = (short)((p->reversed[i >> 1] >> 1) | ((i & 1) << (b - 1)));
    return true;
}

static void fft_execute(const struct fft_plan *p, cplx *x, bool inverse)
{
    int i, len;

    for (i = 0; i < p->n; i++) {
        int j = p->reversed[i];
        if (i < j) {
            cplx t = x[i];
            x[i] = x[j];
            x[j] = t;
        }
    }
    for (len = 2; len <= p->n; len <<= 1) {
        int half = len / 2, stride = p->n / len, k;
        for (i = 0; i < p->n; i += len) {
            for (k = 0; k < half; k++) {
                cplx w = p->twiddle[k * stride];
                cplx u = x[i + k], v;
                if (inverse)
                    w.im = -w.im;
                v = c_mul(x[i + k + half], w);
                x[i + k] = c_add(u, v);
                x[i + k + half] = c_sub(u, v);
            }
        }
    }
    if (inverse) {
        for (i = 0; i < p->n; i++) {
            x[i].re /= p->n;
            x[i].im /= p->n;
        }
    }
}

/* ---- analysis -------------------------------------------------------------- */

struct peak { double bin, amplitude; };

static int find_peaks(const double *mag, int n, double floor_level,
                      struct peak *out, int max)
{
    int i, count = 0;

    for (i = 1; i < n - 1 && count < max; i++) {
        if (mag[i] > floor_level && mag[i] > mag[i - 1] && mag[i] >= mag[i + 1]) {
            double a = mag[i - 1], b = mag[i], c = mag[i + 1];
            double delta = 0.5 * (a - c) / (a - 2 * b + c);
            out[count].bin = i + delta;
            out[count].amplitude = b - 0.25 * (a - c) * delta;
            count++;
        }
    }
    return count;
}

static long round_to(double v, double unit)
{
    double q = v / unit;
    return (long)(q < 0 ? q - 0.5 : q + 0.5);
}

int main(void)
{
    static struct fft_plan plan;
    static cplx x[MAX_N], y[MAX_N];
    static double signal[MAX_N], mag[MAX_N / 2];
    static const double tone[3][3] = {      /* frequency (bins), amplitude, phase */
        { 20.0, 1.0, 0.0 }, { 57.25, 0.5, 1.0 }, { 130.5, 0.25, 2.0 }
    };
    struct peak peaks[8];
    double energy_t = 0, energy_f = 0, worst = 0;
    uint32_t h = 7;
    int i, j, n = MAX_N, count, ok = 0;

    if (fft_plan_init(&plan, 100) || !fft_plan_init(&plan, n))
        return 1;

    ok += my_fabs(my_sin(PI / 6) - 0.5) < 1e-12;
    ok += my_fabs(my_cos(-100.0) - 0.86231887228768389) < 1e-10;
    ok += my_fabs(my_sqrt(2.0) - 1.4142135623730951) < 1e-12;

    for (i = 0; i < n; i++) {
        signal[i] = 0.02;
        for (j = 0; j < 3; j++)
            signal[i] += tone[j][1] * my_sin(2 * PI * tone[j][0] * i / n + tone[j][2]);
        x[i].re = signal[i] * (0.5 - 0.5 * my_cos(2 * PI * i / n));
        x[i].im = 0;
        energy_t += x[i].re * x[i].re;
        y[i] = x[i];
    }
    fft_execute(&plan, x, false);
    for (i = 0; i < n; i++)
        energy_f += x[i].re * x[i].re + x[i].im * x[i].im;
    ok += my_fabs(energy_t - energy_f / n) < 1e-8 * energy_t;       /* Parseval */

    for (i = 0; i < n / 2; i++)
        mag[i] = my_sqrt(x[i].re * x[i].re + x[i].im * x[i].im) * 4 / n;
    count = find_peaks(mag, n / 2, 0.1, peaks, 8);
    ok += count == 3;
    for (i = 0; i < count && i < 3; i++) {
        ok += my_fabs(peaks[i].bin - tone[i][0]) < 0.1;
        h = h * 131 + (uint32_t)round_to(peaks[i].bin, 0.0301);
        h = h * 131 + (uint32_t)round_to(peaks[i].amplitude, 0.00703);
        h %= 1000003u;
    }

    fft_execute(&plan, x, true);
    for (i = 0; i < n; i++) {
        double e = my_fabs(x[i].re - y[i].re) + my_fabs(x[i].im);
        if (e > worst)
            worst = e;
    }
    ok += worst < 1e-12;

    /* fast convolution of two integer sequences, exact after rounding */
    for (i = 0; i < n; i++) {
        x[i].re = i < 200 ? (i * i) % 23 : 0;
        y[i].re = i < 150 ? (i * 7) % 11 - 5 : 0;
        x[i].im = y[i].im = 0;
    }
    fft_execute(&plan, x, false);
    fft_execute(&plan, y, false);
    for (i = 0; i < n; i++)
        x[i] = c_mul(x[i], y[i]);
    fft_execute(&plan, x, true);
    for (i = 0; i < 349; i++) {
        long direct = 0;
        for (j = i < 150 ? 0 : i - 149; j <= i && j < 200; j++)
            direct += (long)((j * j) % 23) * (((i - j) * 7) % 11 - 5);
        if (direct != round_to(x[i].re, 1.0))
            return 2;
        h = (h * 131 + (uint32_t)(direct + 100000)) % 1000003u;
    }
    if (ok != 9)
        return 10 + ok;
    return (int)(20 + h % 230);
}
