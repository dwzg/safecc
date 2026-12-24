/* Floating types in the safe profile: arrays of float and double, counted
   pointers to them, and comparisons (C17 6.5.2.1, 6.5.8). */
#include <safecc.h>

static const double table[3] = {0.5, 1.5, -2.25};

static double dot(const double *__counted_by(n) a, const double *__counted_by(n) b, int n)
{
	double s = 0;
	for (int i = 0; i < n; i++) s += a[i] * b[i];
	return s;
}

/* the least and the greatest */
static int range(const float *__counted_by(n) a, int n, float *lo, float *hi)
{
	if (n <= 0) return 0;
	*lo = a[0];
	*hi = a[0];
	for (int i = 1; i < n; i++) {
		if (a[i] < *lo) *lo = a[i];
		if (!(a[i] <= *hi)) *hi = a[i];
	}
	return 1;
}

int main(void)
{
	double a[2] = {1, 2.5f}, b[2] = {4, -5};
	if (dot(a, b, 2) != -8.5) return 1;
	if (dot(table, table, 3) != 7.5625) return 2;
	float lo = 0, hi = 0, fs[4] = {3, -1, 4, -9.5f};
	if (!range(fs, 4, &lo, &hi) || lo != -9.5f || hi != 4) return 3;
	return sizeof a + sizeof fs;
}
