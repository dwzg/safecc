/* Bit-fields of long long int and unsigned long long int, of widths over
   that of int, too (C17 6.7.2.1p5, p10; 6.3.1.3p2): their bytes do not fit
   in an unsigned int. */
struct s {
	unsigned long long a : 40, b : 24;
	long long c : 33, d : 31;
	unsigned long long e : 64;
	long long f : 64;
	unsigned g : 5;
	long long h : 50;
};
static struct s x[4] = { { 0xffffffffffULL, 1, -1, -2, 3, -4, 5, -6 } };
static unsigned n;
static struct s *next(void) { return &x[n++ & 3]; }

int main(void)
{
	if (x[0].a != 0xffffffffffULL || x[0].b != 1 || x[0].c != -1 || x[0].d != -2 ||
	    x[0].e != 3 || x[0].f != -4 || x[0].g != 5 || x[0].h != -6) return 1;
	/* modulo 2 to the width; the neighbours keep their values */
	x[0].a++;
	x[0].b = 0x1000002;
	if (x[0].a != 0 || x[0].b != 2 || x[0].c != -1) return 2;
	x[0].a--;
	if (x[0].a != 0xffffffffffULL || x[0].b != 2) return 3;
	/* the signed ones, at the ends of their ranges */
	x[1].c = 4294967295LL;
	x[1].d = -1073741824LL;
	if (x[1].c != 4294967295LL || x[1].d != -1073741824LL) return 4;
	x[1].c -= 8589934590LL;
	if (x[1].c != -4294967295LL || x[1].d != -1073741824LL) return 5;
	/* the whole of an unsigned long long */
	x[1].e = 0;
	if (--x[1].e != 18446744073709551615ULL || x[1].e++ != 18446744073709551615ULL || x[1].e != 0) return 6;
	x[1].f = -9223372036854775807LL - 1;
	if (x[1].f >= 0 || x[1].f + 1 != -9223372036854775807LL) return 7;
	/* the value of the assignment, and an address evaluated once */
	unsigned long long v = (next()->a = 0x123456789abcULL);
	if (v != 0x3456789abcULL || x[0].a != v || n != 1) return 8;
	next()->h -= 562949953421311LL;
	next()->h ^= 0xffffffffffLL;
	long long w = next()->h--;
	if (x[1].h != -562949953421311LL || x[2].h != 0xffffffffffLL || w != 0 || x[3].h != -1 || n != 4) return 9;
	struct s y = x[1];
	y.h /= 1000;
	y.a = y.h < 0 ? 1ULL << 39 : 0;
	return y.h == -562949953421LL && y.a >> 39 == 1 && y.g == 0 ? 0 : 10;
}
