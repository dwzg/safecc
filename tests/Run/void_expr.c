/* Void expressions (C17 6.3.2.2): casts to void and calls of functions that
   return void as operands of the comma operator, in the clauses of `for`, and
   as the second and third operands of `?:`, as `assert` is written. Each
   operand is evaluated once, from left to right. */
static unsigned h = 17;
static void mix(unsigned x) { h = h * 31u + x; }

static int n, fails;
static void nop(void) { mix(1); n++; }
static void set(int *p, int v) { mix(2); *p = v; }
static int get(int v) { mix(3); return v; }
static void fail(int line) { mix((unsigned)line); fails++; }
#define ASSERT(c) ((c) ? (void)0 : fail(7))

struct s { int a, b; };
static volatile int vol = 5;

static void clauses(const char *text)
{
	const char *src;
	int skipped = 0;
	for (src = text, set(&skipped, 0); *src; src++, nop())
		if (*src == ' ') skipped++;
	mix((unsigned)skipped);
	for ((void)src, (void)text; skipped > 0; (void)skipped--, nop()) mix(9);
}

static int unused(int x0, int y0, int x1, int y1)
{
	(void)x0, (void)y0, (void)x1, (void)y1;
	(void)0, (void)&x0, (void)"text", (void)(struct s){1, 2};
	return 4;
}

int main(void)
{
	int a = 0, b = 0;
	struct s s = {1, 2}, t;

	clauses("a b  c");
	mix((unsigned)unused(1, 2, 3, 4));

	a = 1, set(&b, a + 1), a = b, nop();
	mix((unsigned)(a * 10 + b));
	nop(), nop(), (void)get(3), nop();
	((void)(a = get(4)), (nop()));
	mix((unsigned)a);
	(void)(nop(), a = get(5), nop());
	mix((unsigned)a);

	/* the operand that is not selected is not evaluated */
	a ? set(&a, 0) : set(&a, 100);
	a ? set(&b, 1) : a++ ? set(&b, 2) : (void)(b = 3, a = 8);
	mix((unsigned)(a * 10 + b));
	(b = 0, get(b)) ? fail(1) : (set(&b, 6), nop());
	mix((unsigned)b);
	&s ? (void)(t = s) : fail(2);
	(void)(t = s, s = t), (void)vol, (void)(vol++);
	mix((unsigned)(t.a + t.b + vol));
	0.0 ? fail(3) : 1.5 ? nop() : fail(4);

	ASSERT(a == 8);
	ASSERT(n == 0), ASSERT(get(1));
	mix((unsigned)(n * 10 + fails));
	return (int)(h % 251u);
}
