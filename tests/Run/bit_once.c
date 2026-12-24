/* The structure of a bit-field that is assigned is determined once, before
   the store (C17 6.5.16p3, 6.5.16.2p3, 6.5.2.4p2, 6.5.3.1p2), also where the
   bytes that are stored are those that its lvalue reads. */
#include <stdint.h>
struct t { unsigned next : 12, w : 4; };
static struct t v[300];

static int by_index(void)
{
	v[0].next = 0;
	v[v[0].next].next = 257;
	if (v[0].next != 257 || v[1].next != 0 || v[257].next != 0) return 1;
	v[0].next = 0;
	v[v[0].next].next += 258;
	if (v[0].next != 258 || v[2].next != 0) return 2;
	v[1].next = 255;
	v[v[2].next + 1].next++;
	if (v[1].next != 256 || v[0].next != 258) return 3;
	v[2].next = 2;
	if (v[v[2].next].next++ != 2 || v[2].next != 3) return 4;
	v[2].next = 2;
	if (--v[v[2].next].next != 1 || v[2].next != 1) return 5;
	v[2].next = 2;
	if ((v[v[2].next].next = 4097) != 1 || v[2].next != 1) return 6;
	return 0;
}

union u {
	union u *q;
	struct { unsigned a : 8, b : 24; } s;
	unsigned char c[sizeof(union u *)];
};
static union u x, y;

static int by_pointer(void)
{
	x.q = &x;
	x.q->s.b = 0x123456;
	if (x.s.b != 0x123456) return 11;
	x.q = &x;
	unsigned o = x.q->s.b;
	x.q->s.b += 0x010203;
	if (x.s.b != ((o + 0x010203) & 0xffffff)) return 12;
	x.q = &x;
	x.q->s.b++;
	if (x.s.b != ((o + 1) & 0xffffff)) return 13;
	y.q = &y;
	y.q->s.b = 7;
	return y.c[1] == 7 && y.c[2] == 0 && y.c[3] == 0 ? 0 : 14;
}

/* an assignment through another address in the right operand, and in a
   function that it calls; the function changes the index too, before or after
   the lvalue is evaluated (6.5.16p3): v[i] is one of two elements, whole */
static int i;
static int other(int j)
{
	v[j].next = 4000;
	i = 1;
	return v[j].next;
}

static int nested(void)
{
	int k = 4;
	v[k].next = (v[k + 1].next = 2049) + 1;
	if (v[4].next != 2050 || v[5].next != 2049) return 21;
	v[k].next += v[k + 2].next |= 1027;
	if (v[4].next != 3077 || v[6].next != 1027) return 22;
	i = 0;
	v[0].next = v[1].next = 0;
	v[i].next = other(7);
	if (v[0].next + v[1].next != 4000 || (v[0].next != 0 && v[1].next != 0)) return 23;
	return 0;
}

int main(void)
{
	int r;
	if ((r = by_index()) || (r = by_pointer()) || (r = nested())) return r;
	return 42;
}
