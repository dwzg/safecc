/* Elements of an array from a constant one on, as the argument for a parameter
   declared with __counted_by, and the pointer one past the last element with
   the count 0 (C17 6.5.6p8, 6.5.3.2p3). */
#include <safecc.h>
#define LEN(a) (int)(sizeof(a) / sizeof *(a))

struct packet { unsigned char len; unsigned char data[6]; short sums[2][3]; };
static int table[4] = {1, 2, 3, 4};
static const short primes[] = {2, 3, 5, 7, 11};

static int sum(const int *__counted_by(n) p, int n)
{
	int s = 0;
	for (int i = 0; i < n; i++) s += p[i];
	return s;
}

static long sums(const short *__counted_by(n) p, unsigned n)
{
	long s = n;
	for (unsigned i = 0; i < n; i++) s = 3 * s + p[i];
	return s;
}

static void fill(unsigned char *__counted_by(n) p, int n, int v)
{
	for (int i = 0; i < n; i++) p[i] = (unsigned char)(v + i);
}

static int parts(struct packet *p)
{
	/* the header stays, and nothing is written past the end */
	fill(&p->data[2], 4, 250);
	fill(p->data + 6, 0, 9);
	p->sums[1][2] = 4;
	return p->data[1] + p->data[2] + p->data[5] + (int)sums(p->sums[1] + 1, 2);
}

int main(void)
{
	int a[4] = {10, 20, 30, 40};
	if (sum(&a[4], 0) != 0 || sum(a + 4, 0) != 0) return 1;
	if (sum(a + 1, 3) != 90 || sum(&a[2], 2) != 70 || sum(&a[3], 1) != 40) return 2;
	if (sum(&table[LEN(table)], 0) || sum(table + 2, LEN(table) - 2) != 7) return 3;
	if (sums(primes + 5, 0) != 0 || sums(&primes[1], 4) != 4 * 81 + 3 * 27 + 5 * 9 + 7 * 3 + 11) return 4;
	struct packet p = {1, {2, 3}, {{0}}};
	if (parts(&p) != 3 + 250 + 253 + 22) return 5;
	if (p.len != 1 || p.data[0] != 2 || p.sums[0][0]) return 6;
	return sum(a + 0, 4);
}
