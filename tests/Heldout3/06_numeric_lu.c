/*
 * Dense linear algebra kernels: LU factorisation with partial pivoting,
 * triangular solves, condition estimate and iterative refinement.
 *
 * Matrices are stored by rows; a[i][j], 0 <= i,j < n <= NMAX.
 */
#include <float.h>

#define NMAX 12

typedef double Matrix[NMAX][NMAX];
typedef double Vector[NMAX];

static double dabs(double x) { return x < 0.0 ? -x : x; }

/* Newton iteration for sqrt(x), x >= 0 */
static double dsqrt(double x)
{
    double y, yold;
    int it;

    if (x <= 0.0)
        return 0.0;
    y = x > 1.0 ? x : 1.0;
    for (it = 0; it < 200; it++) {
        yold = y;
        y = 0.5 * (y + x / y);
        if (dabs(y - yold) <= 4.0 * DBL_EPSILON * y)
            break;
    }
    return y;
}

static double norm2(int n, const Vector v)
{
    double s = 0.0;
    for (int i = 0; i < n; i++)
        s += v[i] * v[i];
    return dsqrt(s);
}

static double norm_inf(int n, Matrix a)
{
    double big = 0.0;
    for (int i = 0; i < n; i++) {
        double s = 0.0;
        for (int j = 0; j < n; j++)
            s += dabs(a[i][j]);
        if (s > big)
            big = s;
    }
    return big;
}

/* Factor P*A = L*U in place.  Returns 0, or k+1 if pivot k vanishes. */
static int lu_factor(int n, Matrix a, int piv[], int *nswap)
{
    *nswap = 0;
    for (int k = 0; k < n; k++) {
        int p = k;
        for (int i = k + 1; i < n; i++)
            if (dabs(a[i][k]) > dabs(a[p][k]))
                p = i;
        piv[k] = p;
        if (dabs(a[p][k]) < 1.0e-13)
            return k + 1;
        if (p != k) {
            ++*nswap;
            for (int j = 0; j < n; j++) {
                double t = a[p][j];
                a[p][j] = a[k][j];
                a[k][j] = t;
            }
        }
        for (int i = k + 1; i < n; i++) {
            double m = a[i][k] /= a[k][k];
            for (int j = k + 1; j < n; j++)
                a[i][j] -= m * a[k][j];
        }
    }
    return 0;
}

static void lu_solve(int n, Matrix lu, const int piv[], Vector b)
{
    for (int k = 0; k < n; k++) {
        double t = b[piv[k]];
        b[piv[k]] = b[k];
        b[k] = t;
    }
    for (int i = 1; i < n; i++)
        for (int j = 0; j < i; j++)
            b[i] -= lu[i][j] * b[j];
    for (int i = n - 1; i >= 0; i--) {
        for (int j = i + 1; j < n; j++)
            b[i] -= lu[i][j] * b[j];
        b[i] /= lu[i][i];
    }
}

static void residual(int n, Matrix a, const Vector x, const Vector b, Vector r)
{
    for (int i = 0; i < n; i++) {
        double s = b[i];
        for (int j = 0; j < n; j++)
            s -= a[i][j] * x[j];
        r[i] = s;
    }
}

static void copy_matrix(int n, Matrix dst, Matrix src)
{
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            dst[i][j] = src[i][j];
}

/* infinity norm condition number through the explicit inverse */
static double condition(int n, Matrix a, Matrix lu, const int piv[])
{
    static Matrix inv;
    Vector e;

    for (int j = 0; j < n; j++) {
        for (int i = 0; i < n; i++)
            e[i] = (i == j) ? 1.0 : 0.0;
        lu_solve(n, lu, piv, e);
        for (int i = 0; i < n; i++)
            inv[i][j] = e[i];
    }
    return norm_inf(n, a) * norm_inf(n, inv);
}

static double determinant(int n, Matrix lu, int nswap)
{
    double d = (nswap % 2) ? -1.0 : 1.0;
    for (int i = 0; i < n; i++)
        d *= lu[i][i];
    return d;
}

static int nint_(double x)
{
    return (int)(x < 0.0 ? x - 0.5 : x + 0.5);
}

int main(void)
{
    static Matrix a, lu;
    Vector x, b, r;
    int piv[NMAX], nswap, info, n;
    int score = 0;

    /* 1. a small system with a known solution (2, 3, -1) */
    static Matrix a1 = { { 2, 1, -1 }, { -3, -1, 2 }, { -2, 1, 2 } };
    Vector b1 = { 8, -11, -3 };
    copy_matrix(3, lu, a1);
    info = lu_factor(3, lu, piv, &nswap);
    lu_solve(3, lu, piv, b1);
    if (info == 0)
        score += 100 * nint_(b1[0]) + 10 * nint_(b1[1]) + nint_(b1[2]);
    score += nint_(determinant(3, lu, nswap));

    /* 2. second difference matrix, det = n + 1 */
    n = 10;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            a[i][j] = i == j ? 2.0 : (i - j == 1 || j - i == 1) ? -1.0 : 0.0;
    copy_matrix(n, lu, a);
    if (lu_factor(n, lu, piv, &nswap) == 0) {
        score += 3 * nint_(determinant(n, lu, nswap));
        score += nint_(condition(n, a, lu, piv));       /* exactly 60 */
    }

    /* 3. Hilbert matrix of order 6 with one step of refinement */
    n = 6;
    for (int i = 0; i < n; i++) {
        b[i] = 0.0;
        for (int j = 0; j < n; j++) {
            a[i][j] = 1.0 / (double)(i + j + 1);
            b[i] += a[i][j];
        }
        x[i] = b[i];
    }
    copy_matrix(n, lu, a);
    info = lu_factor(n, lu, piv, &nswap);
    lu_solve(n, lu, piv, x);
    residual(n, a, x, b, r);
    lu_solve(n, lu, piv, r);
    for (int i = 0; i < n; i++)
        x[i] += r[i];
    residual(n, a, x, b, r);
    if (info == 0 && norm2(n, r) < 1.0e-13)
        score += 7;
    for (int i = 0; i < n; i++)
        if (dabs(x[i] - 1.0) < 1.0e-6)
            score += 2;

    /* 4. a singular matrix must be reported at the third pivot */
    static Matrix s = { { 1, 2, 3 }, { 4, 5, 6 }, { 7, 8, 9 } };
    score += 5 * lu_factor(3, s, piv, &nswap);

    return score % 256;
}
