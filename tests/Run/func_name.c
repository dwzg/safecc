/* `__func__` (C17 6.4.2.2): in each function an array of const char with
   static storage duration that holds the function's name. */
#include <stddef.h>

static unsigned h = 17;
static void mix(unsigned x) { h = h * 31u + x; }
static void puts(const char *s) { while (*s) mix((unsigned char)*s++); mix(10); }
static int len(const char *s) { int n = 0; while (s[n]) n++; return n; }
static int same(const char *a, const char *b)
{
	while (*a && *a == *b) a++, b++;
	return *a == *b;
}

#define HERE() puts(__func__)
#define CHECK(c) ((c) ? (void)0 : fail(__func__, #c))

static int fails;
static void fail(const char *fn, const char *what) { puts(fn); puts(what); fails++; }

static const char *a(void) { return __func__; }
static const char *longer_name_2(void) { return __func__; }

/* the size is that of the array, with the null character; not evaluated */
static int size_of_name(void) { return (int)sizeof __func__; }
static int size_in_dim(void) { char b[sizeof __func__]; return (int)sizeof b; }

/* in a nested block, in an initializer, of static storage duration too */
static const char *nested(int k)
{
	if (k) {
		for (int i = 0; i < 2; i++) {
			const char *p = __func__;
			static const char *const q = __func__;
			if (i == k) return p == q ? q : NULL;
		}
	}
	return &__func__[3];
}

/* one object for all calls (6.4.2.2p1: `static`) */
static const char *rec(int n) { return n ? rec(n - 1) : __func__; }

/* the parameters come before the brace; a parameter may share no name with it */
static char nth(int i) { return __func__[i]; }

/* subscripts, `*`, `&`, a pointer difference, a jump over the brace's start */
static int uses(int k)
{
	int n = 0;
	switch (k) {
	case 0: n = *__func__; break;
	case 1: n = (int)(&__func__[4] - __func__); break;
	case 2: n = (int)sizeof(*__func__); break;
	default: n = (int)(sizeof(&__func__) / sizeof(char *)); break;
	}
	return n;
}

/* the name is a string of its own even where a literal has the same characters */
static int beside(void) { return same(__func__, "beside") && same("beside", __func__); }

/* a function that returns a pointer to a function, and one named by a macro */
static int one(void) { return len(__func__); }
static int (*pick(void))(void) { puts(__func__); return one; }
#define NAME(x) name_ ## x
static const char *NAME(7)(void) { return __func__; }

_Static_assert(sizeof(char) == 1, "file scope has no function");

int main(void)
{
	_Static_assert(sizeof __func__ == 5, "main and its null character");
	puts(a());
	puts(longer_name_2());
	mix((unsigned)size_of_name());
	mix((unsigned)size_in_dim());
	puts(nested(0));
	puts(nested(1));
	puts(rec(3));
	CHECK(nested(1) == nested(1) && rec(0) == rec(2));
	mix((unsigned char)nth(0));
	mix((unsigned char)nth(2));
	for (int k = 0; k < 4; k++) mix((unsigned)uses(k));
	mix((unsigned)beside());
	mix((unsigned)pick()());
	puts(name_7());
	HERE();
	CHECK(fails == 0);
	if (h != 0u) CHECK(fails == 1);
	return (int)(h % 251u);
}
