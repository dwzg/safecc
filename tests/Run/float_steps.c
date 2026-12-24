/* Compound assignments of a floating type to lvalues with side effects, and
   of an integer with a floating right operand: the object is determined once
   (C17 6.5.16.2p3), after or before the right operand (6.5.16p3), and the
   value is that of the object after the assignment (6.5.16p3). */
#include <stddef.h>
static double y[4] = {1, 2, 3, 4}, x[4] = {10, 20, 30, 40};
static float f[4] = {1, 2, 3, 4};
static int n[4] = {7, 8, 9, 10};
static int calls;
struct s { int k; double d; float g[2]; };
static struct s v[3] = {{1, 1.5, {1, 2}}, {2, 2.5, {3, 4}}, {3, 3.5, {5, 6}}};

static double next(void) { return ++calls; }

/* the right operand has such an assignment of its own */
static double inner(void)
{
	double *q = x;
	*q++ -= 1;
	return *q;
}

static void axpy(int m, double a, const double *restrict p, double *restrict q)
{
	while (m-- > 0)
		*q++ += a * *p++;
}

int main(void)
{
	axpy(4, 0.5, x, y);
	if (y[0] != 6 || y[1] != 12 || y[2] != 18 || y[3] != 24) return 1;

	int i = 0;
	f[i++] *= 2.5;
	f[i++] -= 0.5f;
	f[i++] /= 2;
	f[i--] += 1;
	if (i != 2 || f[0] != 2.5f || f[1] != 1.5f || f[2] != 1.5f || f[3] != 5) return 2;

	/* an integer object: the conversion back (6.3.1.4p1) */
	int *p = n;
	*p++ *= 1.5;
	*p++ += 0.75;
	*p-- -= 0.5;
	*p-- /= 0.5;
	if (p != n || n[0] != 10 || n[1] != 16 || n[2] != 8 || n[3] != 10) return 3;

	/* members, and an index computed with a side effect */
	struct s *q = v;
	q++->d += 1;
	(*q--).d *= 2;
	i--;
	(q + 1)->g[i--] += 0.25;
	if (q != v || i != 0 || v[0].d != 2.5 || v[1].d != 5 || v[1].g[1] != 4.25f) return 4;

	/* the value of the assignment, one in the operand of another */
	double *a = y, *b = x;
	double r = *a++ += *b++ += 0.5;
	if (r != 16.5 || y[0] != 16.5 || x[0] != 10.5 || a != y + 1 || b != x + 1) return 5;

	/* calls in the right operand, each once */
	a = y;
	*a++ += next() * 2;
	*a++ += next() + inner();
	if (calls != 2 || y[0] != 18.5 || y[1] != 34 || x[0] != 9.5 || a != y + 2) return 6;

	/* in a condition and a comma */
	a = y;
	int c = 0;
	for (i = 0; i < 4; i++, c += (*a++ -= 1) > 17)
		;
	return c == 3 && a == y + 4 ? 77 : 7;
}
