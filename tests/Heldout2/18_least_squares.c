/* Polynomial least squares by Householder QR.  Matrices are column-major
 * with an explicit leading dimension, in the LAPACK tradition. */
#include <float.h>
#include <stddef.h>
#include <stdint.h>

#define A(i, j) a[(i) + (j) * lda]

typedef enum { LS_OK = 0, LS_BADARG = -1, LS_RANK = -2 } ls_status;

static double ls_abs(double x) { return x < 0 ? -x : x; }

/* Newton's iteration on a value scaled into [1, 4). */
static double ls_sqrt(double x)
{
    double scale = 1, r;
    int i;

    if (!(x > 0))
        return 0;
    while (x >= 4) { x /= 4; scale *= 2; }
    while (x < 1)  { x *= 4; scale /= 2; }
    r = 1.5;
    for (i = 0; i < 6; i++)
        r = 0.5 * (r + x / r);
    return r * scale;
}

static double nrm2(ptrdiff_t n, const double *x)
{
    double big = 0, sum = 0;
    ptrdiff_t i;

    for (i = 0; i < n; i++)
        if (ls_abs(x[i]) > big)
            big = ls_abs(x[i]);
    if (big == 0)
        return 0;
    for (i = 0; i < n; i++) {
        double t = x[i] / big;
        sum += t * t;
    }
    return big * ls_sqrt(sum);
}

static double dot(ptrdiff_t n, const double *x, const double *y)
{
    double s = 0;
    while (n-- > 0)
        s += *x++ * *y++;
    return s;
}

/* y += alpha * x */
static void axpy(ptrdiff_t n, double alpha, const double *x, double *y)
{
    while (n-- > 0)
        *y++ += alpha * *x++;
}

/* Factor the m-by-n matrix a in place.  R overwrites the upper triangle; the
 * vectors v (with v[0] = 1 implied) go below the diagonal, factors in tau. */
static ls_status qr_factor(ptrdiff_t m, ptrdiff_t n, double *a, ptrdiff_t lda, double *tau)
{
    ptrdiff_t j, k;
    double rmax = 0;

    if (m < n || n < 1 || lda < m)
        return LS_BADARG;
    for (k = 0; k < n; k++) {
        double alpha = A(k, k);
        double norm = nrm2(m - k, &A(k, k));
        double beta = alpha > 0 ? -norm : norm;
        ptrdiff_t i;

        if (norm == 0) {
            tau[k] = 0;
            return LS_RANK;
        }
        tau[k] = (beta - alpha) / beta;
        for (i = k + 1; i < m; i++)
            A(i, k) /= alpha - beta;
        A(k, k) = beta;
        for (j = k + 1; j < n; j++) {
            double w = A(k, j) + dot(m - k - 1, &A(k + 1, k), &A(k + 1, j));
            w *= tau[k];
            A(k, j) -= w;
            axpy(m - k - 1, -w, &A(k + 1, k), &A(k + 1, j));
        }
        if (ls_abs(beta) > rmax)
            rmax = ls_abs(beta);
        if (ls_abs(beta) < rmax * (double)m * 1e-14)
            return LS_RANK;
    }
    return LS_OK;
}

/* b := Q' b, then solve R x = b.  Returns the norm of the residual. */
static double qr_solve(ptrdiff_t m, ptrdiff_t n, const double *a, ptrdiff_t lda,
                       const double *tau, double *b)
{
    ptrdiff_t k;

    for (k = 0; k < n; k++) {
        double w = tau[k] * (b[k] + dot(m - k - 1, &A(k + 1, k), b + k + 1));
        b[k] -= w;
        axpy(m - k - 1, -w, &A(k + 1, k), b + k + 1);
    }
    for (k = n - 1; k >= 0; k--) {
        b[k] /= A(k, k);
        axpy(k, -b[k], &A(0, k), b);
    }
    return nrm2(m - n, b + n);
}

#undef A

#define MAXM 60
#define MAXN 8

struct fit {
    int degree;
    double x0, scale;           /* t = (x - x0) * scale */
    double coef[MAXN];
    double residual;
};

static ls_status polyfit(struct fit *f, int degree, const double *x, const double *y, int m)
{
    static double a[MAXM * MAXN], b[MAXM];
    double tau[MAXN], lo, hi;
    ls_status st;
    int i, j;

    if (degree < 0 || degree >= MAXN || m > MAXM || m <= degree)
        return LS_BADARG;
    lo = hi = x[0];
    for (i = 1; i < m; i++) {
        if (x[i] < lo) lo = x[i];
        if (x[i] > hi) hi = x[i];
    }
    f->degree = degree;
    f->x0 = (lo + hi) / 2;
    f->scale = hi > lo ? 2 / (hi - lo) : 1;
    for (i = 0; i < m; i++) {
        double t = (x[i] - f->x0) * f->scale, p = 1;
        for (j = 0; j <= degree; j++) {
            a[i + j * m] = p;
            p *= t;
        }
        b[i] = y[i];
    }
    st = qr_factor(m, degree + 1, a, m, tau);
    if (st != LS_OK)
        return st;
    f->residual = qr_solve(m, degree + 1, a, m, tau, b);
    for (j = 0; j <= degree; j++)
        f->coef[j] = b[j];
    return LS_OK;
}

static double polyeval(const struct fit *f, double x)
{
    double t = (x - f->x0) * f->scale, v = 0;
    int j;

    for (j = f->degree; j >= 0; j--)
        v = v * t + f->coef[j];
    return v;
}

static int close_to(double got, double want, double tol)
{
    return ls_abs(got - want) <= tol * (1 + ls_abs(want));
}

/* Thermistor calibration: resistance in ohms against degrees Celsius. */
static const double kohm[] = {
    32.650, 25.390, 19.900, 15.710, 12.490, 10.000, 8.057, 6.531, 5.327, 4.369, 3.603
};
static const double celsius[] = { 0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50 };

int main(void)
{
    double x[MAXM], y[MAXM], last;
    struct fit f;
    uint32_t h = 1, noise = 12345;
    int i, d, passed = 0;

    passed += close_to(ls_sqrt(2.0), 1.4142135623730951, 1e-14);
    passed += close_to(ls_sqrt(1e-20), 1e-10, 1e-14);
    passed += ls_sqrt(0) == 0;
    passed += DBL_DIG >= 15;

    /* exact data must be reproduced */
    for (i = 0; i < 25; i++) {
        x[i] = 0.5 * i - 3;
        y[i] = ((0.25 * x[i] - 1) * x[i] + 2) * x[i] - 7;
    }
    if (polyfit(&f, 3, x, y, 25) != LS_OK)
        return 1;
    passed += f.residual < 1e-11;
    passed += close_to(polyeval(&f, 0), -7, 1e-12);
    passed += close_to(polyeval(&f, 20), 1633, 1e-9);

    /* linear regression with a closed-form answer */
    for (i = 0; i < 5; i++)
        x[i] = i;
    y[0] = 1; y[1] = 3; y[2] = 2; y[3] = 5; y[4] = 4;
    if (polyfit(&f, 1, x, y, 5) != LS_OK)
        return 2;
    passed += close_to(polyeval(&f, 1) - polyeval(&f, 0), 0.8, 1e-13);
    passed += close_to(polyeval(&f, 0), 1.4, 1e-13);
    passed += close_to(f.residual * f.residual, 3.6, 1e-13);

    /* degenerate and invalid problems */
    for (i = 0; i < 5; i++)
        x[i] = 7;
    passed += polyfit(&f, 1, x, y, 5) == LS_RANK;
    passed += polyfit(&f, 5, x, y, 5) == LS_BADARG;
    passed += polyfit(&f, MAXN, x, y, 5) == LS_BADARG;

    /* the residual shrinks with the degree */
    last = DBL_MAX;
    for (d = 1; d <= 5; d++) {
        if (polyfit(&f, d, kohm, celsius, 11) != LS_OK)
            return 3;
        passed += f.residual < last;
        last = f.residual;
        h = h * 263 + (uint32_t)(f.residual * 1000 + 0.5);
        h = h * 263 + (uint32_t)(polyeval(&f, 11.0) * 1000 + 0.5);
    }

    /* noisy parabola */
    for (i = 0; i < MAXM; i++) {
        noise = noise * 1103515245u + 12345u;
        x[i] = i * 0.1;
        y[i] = 3 - 2 * x[i] + 0.5 * x[i] * x[i] + ((double)(noise >> 16 & 1023) - 511.5) / 10000;
    }
    if (polyfit(&f, 2, x, y, MAXM) != LS_OK)
        return 4;
    passed += close_to(f.coef[2] * f.scale * f.scale, 0.5, 0.02);
    passed += ls_abs(polyeval(&f, 2) - 1) < 0.05;
    h = h * 263 + (uint32_t)(f.residual * 100000 + 0.5);

    if (passed != 20)
        return 10 + passed;
    return (int)(40 + h % 210);
}
