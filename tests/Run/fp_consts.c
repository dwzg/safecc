/* Arithmetic constant expressions (C17 6.6p6, p8) with comparisons and the
   conditional operator on floating constants, in the initializers of objects
   with static storage duration, as fixed-point macros give them. */
#include <stdint.h>

typedef int32_t q16_t;
typedef int16_t q15_t;
#define Q16(x) ((q16_t)((x) * 65536.0 + ((x) < 0 ? -0.5 : 0.5)))
#define Q15(x) ((q15_t)((x) >= 1.0f ? 32767 : (x) <= -1.0f ? -32768 : (x) * 32768.0f))
#define ABS(x) ((x) < 0 ? -(x) : (x))
#define MAX(a, b) ((a) > (b) ? (a) : (b))

static const q16_t gains[] = { Q16(0.0625), Q16(-1.5), Q16(0), Q16(1e-5), Q16(-1e-9), Q16(32767.99) };
static const q15_t coef[4] = { Q15(0.5), Q15(-0.25), Q15(1.0), Q15(-2) };
static double d = ABS(-2.5), e = MAX(1, 2.5f), z = MAX(3, 2.5);
static float f = 1 ? 2 : 0.5;
static int cmp[] = { 1.0 < 2, 2.0f <= 1, 0.1f == 0.1, 0.1f != 0.1, 1e300 * 1e10 > 1e308, -0.0 == 0.0,
	0.0 / 0.0 == 0.0 / 0.0, 0.0 / 0.0 != 1, 3 > 2.5f };
static struct { q16_t lo, hi; char c; } lim = { Q16(-0.75), Q16(+0.75), 1.5 > 1 ? 'y' : 'n' };

static unsigned h = 17;
static void mix(int x) { h = h * 31u + (unsigned)x; }

/* the same at run time, with operands that are no constants */
static q16_t q16(double x) { return Q16(x); }

int main(void)
{
	static const q16_t block = Q16(3.14159);
	for (int i = 0; i < 6; i++) mix(gains[i]);
	for (int i = 0; i < 4; i++) mix(coef[i]);
	for (int i = 0; i < 9; i++) mix(cmp[i]);
	mix((int)(d * 100)), mix((int)(e * 100)), mix((int)(z * 100)), mix((int)(f * 100));
	mix(lim.lo), mix(lim.hi), mix(lim.c), mix(block);
	if (gains[0] != q16(0.0625) || gains[1] != q16(-1.5) || gains[3] != q16(1e-5) || block != q16(3.14159)) return 1;
	/* constants in the body of a function */
	mix((1.0 < 2.0) + (2.5 > 3 ? 10 : 20) + (int)(1.0 ? 0.5 : 2) * 4 + (1.5 == 1.5f));
	double x = 0.0;
	mix((x < 1.0 ? 1.5 : 2) > (1 > 0.5 ? 1.25f : 3));
	return (int)(h % 251u);
}
