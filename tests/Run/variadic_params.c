/* Functions with more than seven parameters before an ellipsis (§6.5.2.2p7,
   §6.9.1p9): the last of them are put into a structure (safecc.Front.Rewrite). */
#include <stdarg.h>

long sum(long a, long b, long c, long d, long e, long f, long g, int last, ...);

static double mix(double a, int b, double c, char d, double e, short f, double g, unsigned char h, long double i, ...)
{
	va_list ap;
	va_start(ap, i);
	double r = a + b + c + d + e + f + g + h + (double)i;
	h += 1;                                 /* a parameter is an object (§6.9.1p9) */
	r += h == 0;
	while (b-- > 2) r += va_arg(ap, double);
	va_end(ap);
	return r;
}

/* seven before the ellipsis: as it is */
static int seven(int a, int b, int c, int d, int e, int f, int g, ...)
{
	va_list ap;
	va_start(ap, g);
	int r = va_arg(ap, int) - g;
	va_end(ap);
	return r + a + b + c + d + e + f;
}

static int i;
static int next(void) { return ++i; }

int main(void)
{
	if (sum(1, 2, 3, 4, 5, 6, 7, 3, 10L, 20L, 30L) != 88) return 1;
	if (sum(1, 2, 3, 4, 5, 6, 7, 0) != 28) return 2;                 /* nothing for the ellipsis */
	if (mix(.5, 4, .5, 1, 1., 2, 1., 255, 1.L, 3.5, 1.25f) != 271.75) return 3;
	if (seven(0, 0, 0, 0, 0, 0, 8, 10) != 2) return 4;
	/* calls among the arguments, the ones for the ellipsis too; in which order is unspecified (§6.5.2.2p10) */
	if (sum(0, 0, 0, 0, 0, 0, next(), 2, (long)next(), (long)next()) != 6) return 5;
	return sum(0, 0, 0, 0, 0, 0, 0, 1, sum(0, 0, 0, 0, 0, 0, 0, 1, 42L));
}

long sum(long a, long b, long c, long d, long e, long f, long g, int n, ...)
{
	va_list ap;
	long s = a + b + c + d + e + f + g;
	va_start(ap, n);
	for (; n; n--) s += va_arg(ap, long);
	va_end(ap);
	return s;
}
