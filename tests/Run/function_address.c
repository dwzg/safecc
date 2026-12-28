/* Addresses of functions in integers (C17 6.3.2.3p5, p6): converted back, they
   designate the functions again. */
#include <stdint.h>

typedef int (*op)(int, int);
struct image { uintptr_t entry; int arg; };

static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int start(const struct image *i) { return i->arg + 1; }

static uintptr_t vectors[4];

/* as a boot loader starts a program */
static int boot(const struct image *i) { return ((int (*)(const struct image *))i->entry)(i); }

static int call(int n, int a, int b)
{
	op f = (op)vectors[n];
	return f ? f(a, b) : 100;
}

int main(void)
{
	struct image i = { (uintptr_t)start, 4 };
	vectors[0] = (uintptr_t)add;
	vectors[2] = (uintptr_t)&sub | 0u;
	/* an address in two halves, as registers of a device take it */
	uint32_t half[2] = { (uint32_t)vectors[2], (uint32_t)((uint64_t)vectors[2] >> 32) };
	vectors[3] = (uintptr_t)((uint64_t)half[1] << 32 | half[0]);
	/* its bytes */
	const unsigned char *bytes = (const unsigned char *)&vectors[0];
	uintptr_t again = 0;
	for (unsigned k = 0; k < sizeof again; k++) again |= (uintptr_t)bytes[k] << 8 * k;
	if (vectors[3] != (uintptr_t)sub || (op)again != add) return 1;
	return boot(&i) + call(0, 5, 6) + call(1, 0, 0) - call(2, 9, 2) * call(3, 3, 1) + ((op)again)(2, 3);
}
