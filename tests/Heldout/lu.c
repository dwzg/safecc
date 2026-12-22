/* LU decomposition with partial pivoting: solve, determinant and inverse for
 * small dense systems.  Results are compared with exact integer answers up to
 * a tolerance, then rounded for the exit status. */

#include <float.h>
#include <stdbool.h>

#define N 5

typedef double matrix[N][N];
typedef double vector[N];

static double fabs_(double x) { return x < 0 ? -x : x; }

static int iround(double x)
{
    return (int)(x < 0 ? x - 0.5 : x + 0.5);
}

/* Factor a in place as PA = LU.  Returns the sign of the permutation, 0 if
 * the matrix is singular to working precision. */
static int lu_factor(matrix a, int perm[N])
{
    int sign = 1;

    for (int i = 0; i < N; i++)
        perm[i] = i;

    for (int k = 0; k < N; k++) {
        int p = k;
        for (int i = k + 1; i < N; i++)
            if (fabs_(a[i][k]) > fabs_(a[p][k]))
                p = i;
        if (fabs_(a[p][k]) < 1e4 * DBL_EPSILON)
            return 0;
        if (p != k) {
            for (int j = 0; j < N; j++) {
                double t = a[k][j];
                a[k][j] = a[p][j];
                a[p][j] = t;
            }
            int t = perm[k];
            perm[k] = perm[p];
            perm[p] = t;
            sign = -sign;
        }
        for (int i = k + 1; i < N; i++) {
            double m = a[i][k] /= a[k][k];
            for (int j = k + 1; j < N; j++)
                a[i][j] -= m * a[k][j];
        }
    }
    return sign;
}

static void lu_solve(matrix lu, const int perm[N], const vector b, vector x)
{
    for (int i = 0; i < N; i++) {
        x[i] = b[perm[i]];
        for (int j = 0; j < i; j++)
            x[i] -= lu[i][j] * x[j];
    }
    for (int i = N - 1; i >= 0; i--) {
        for (int j = i + 1; j < N; j++)
            x[i] -= lu[i][j] * x[j];
        x[i] /= lu[i][i];
    }
}

static double determinant(matrix lu, int sign)
{
    double d = sign;
    for (int i = 0; i < N; i++)
        d *= lu[i][i];
    return d;
}

static void copy(matrix dst, matrix src)
{
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            dst[i][j] = src[i][j];
}

static double residual(matrix a, const vector x, const vector b)
{
    double worst = 0;
    for (int i = 0; i < N; i++) {
        double r = -b[i];
        for (int j = 0; j < N; j++)
            r += a[i][j] * x[j];
        if (fabs_(r) > worst)
            worst = fabs_(r);
    }
    return worst;
}

/* max |A * inv - I| */
static double check_inverse(matrix a, matrix lu, const int perm[N])
{
    double worst = 0;
    for (int c = 0; c < N; c++) {
        vector e = { 0 }, col;
        e[c] = 1;
        lu_solve(lu, perm, e, col);
        double r = residual(a, col, e);
        if (r > worst)
            worst = r;
    }
    return worst;
}

int main(void)
{
    matrix a = {
        { 0,  2,  1, -1,  3 },
        { 4, -1,  0,  2,  1 },
        { 1,  1,  5,  0, -2 },
        { 2,  0, -1,  3,  1 },
        { -1, 3,  2,  1,  0 },
    };
    const vector want = { 3, -1, 4, 1, -5 };
    vector b, x;
    matrix lu;
    int perm[N];

    for (int i = 0; i < N; i++) {
        b[i] = 0;
        for (int j = 0; j < N; j++)
            b[i] += a[i][j] * want[j];
    }

    copy(lu, a);
    int sign = lu_factor(lu, perm);
    if (sign == 0)
        return 1;
    lu_solve(lu, perm, b, x);
    for (int i = 0; i < N; i++)
        if (fabs_(x[i] - want[i]) > 1e-10)
            return 2;
    if (residual(a, x, b) > 1e-10 || check_inverse(a, lu, perm) > 1e-10)
        return 3;

    double det = determinant(lu, sign);
    if (fabs_(det - iround(det)) > 1e-9)
        return 4;       /* an integer matrix has an integer determinant */

    /* Make row 4 a combination of two others: must be reported singular. */
    for (int j = 0; j < N; j++)
        a[4][j] = 2 * a[0][j] - a[2][j];
    copy(lu, a);
    if (lu_factor(lu, perm) != 0)
        return 5;

    int d = iround(det);
    if (d < 0)
        d = -d;
    return (d + iround(x[2]) * 10 + iround(x[4])) % 120 + 6;
}
