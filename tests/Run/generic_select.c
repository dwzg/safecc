/* Generic selections as programs use them (C17 6.5.1.1): functions for the types of
   their arguments, lvalues, and expressions that are not selected. */
struct vec { int x, y; };
union num { int i; float f; };

static int calls;
static int abs_i(int x) { calls++; return x < 0 ? -x : x; }
static long abs_l(long x) { calls++; return x < 0 ? -x : x; }
static double abs_d(double x) { calls++; return x < 0 ? -x : x; }
static float abs_f(float x) { calls++; return x < 0 ? -x : x; }
static int len(const char *s) { int n = 0; while (s[n]) n++; return n; }
static int one(const int *p) { return *p; }
static int sum(const struct vec *v) { return v->x + v->y; }

#define ABS(x) _Generic((x), int: abs_i, long: abs_l, float: abs_f, double: abs_d)(x)
#define SIZE(p) _Generic((p), char *: len, const char *: len, int *: one, const int *: one, \
                         struct vec *: sum, const struct vec *: sum)(p)
#define NAME(x) _Generic((x), unsigned char: 'c', short: 's', int: 'i', unsigned: 'u', long: 'l', \
                         float: 'f', double: 'd', long double: 'L', void *: 'p', default: '?')

static int table[3] = { 7, 8, 9 };
static const struct vec v = { 3, 4 };

int main(void)
{
	int i = -5, *p = table;
	long l = -6;
	float f = -1.5f;
	double d = -2.25;
	unsigned char c = 200;
	short s = 1;
	volatile int vi = 1;
	struct vec w = { 1, 2 };
	union num u = { 5 };

	if (ABS(i) != 5 || ABS(l) != 6 || ABS(f) != 1.5f || ABS(d) != 2.25 || calls != 4) return 1;
	if (SIZE("four") != 4 || SIZE(table) != 7 || SIZE(&v) != 7 || SIZE(&w) != 3) return 2;
	/* the type after lvalue conversion and promotion */
	if (NAME(c) != 'c' || NAME(+c) != 'i' || NAME(s) != 's' || NAME(c + 1u) != 'u') return 3;
	if (NAME(vi) != 'i' || NAME(f * 2) != 'f' || NAME(f * 2.0) != 'd' || NAME((void *)p) != 'p') return 4;
	if (NAME(p) != '?' || NAME(l + i) != 'l' || NAME(1.0L) != 'L') return 5;
	/* the controlling expression and the others are not evaluated */
	if (_Generic(i++, int: i, default: i--) != -5 || _Generic(abs_i(i), long: abs_i(i), int: 3) != 3) return 6;
	if (i != -5 || calls != 4) return 7;
	/* an lvalue, if the expression is one */
	_Generic(i, int: i, long: l) = 9;
	_Generic(l, int: i, long: l) += 1;
	_Generic(p, int *: p, default: &i)[1]++;
	*_Generic(p, int *: &w.y, default: &w.x) = 20;
	_Generic(w, struct vec: w, default: v).x -= 3;
	if (i != 9 || l != -5 || table[1] != 9 || w.y != 20 || w.x != -2) return 8;
	if (sizeof _Generic(c, unsigned char: d, default: c) != sizeof(double)) return 9;
	if (_Generic(u, union num: u.i, struct vec: u.i + 1) != 5) return 10;
	/* one in another, and with side effects in the one selected */
	p += _Generic(_Generic(l, long: i, default: d), int: i++, double: 0) - 8;
	return *p == 9 && i == 10 ? 0 : 11;
}
