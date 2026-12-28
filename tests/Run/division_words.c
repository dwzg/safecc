/* Quotients and remainders of 64-bit integers (C17 6.5.5p5, p6), and
   quotients of double and float, for operands around the places where the
   functions that compute them take another way: words that are 0, a high word
   below the divisor, a remainder of 64 bits, digits that are 0 or all ones.
   A checksum of all results, and the law that ties / to %. */
typedef unsigned long long U;
typedef long long L;

static U sum = 1469598103934665603u;
static int bad;

static void mix(U x) { sum = (sum ^ x) * 1099511628211u; }

static void ints(U a, U b)
{
	if (b == 0) return;
	U q = a / b, r = a % b;
	if (q * b + r != a || r >= b) bad = 1;
	mix(q);
	mix(r);
	if (a == 1ull << 63 && b == ~0ull) return; /* 6.5.5p6: undefined */
	if ((L)a / (L)b * (L)b + (L)a % (L)b != (L)a) bad = 1;
	mix((U)((L)a / (L)b));
	mix((U)((L)a % (L)b));
}

/* The bits of a quotient, but one pattern for every NaN (Annex F.2.1). */
static void reals(U a, U b)
{
	union { U u; double d; } x, y, z;
	union { unsigned u; float f; } p, q, r;
	x.u = a;
	y.u = b;
	z.d = x.d / y.d;
	mix(z.d != z.d ? 1 : z.u);
	p.u = (unsigned)(a >> 32);
	q.u = (unsigned)(b >> 32);
	r.f = p.f / q.f;
	mix(r.f != r.f ? 1 : r.u);
}

static const U edge[] = {
	0, 1, 2, 3, 10, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000, 0x100000001, 0x1ffffffff,
	0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001, 0xfffffffeffffffff,
	0xffffffff00000000, 0xffffffffffffffff, 0x3ff0000000000000, 0x3fefffffffffffff,
	0x000fffffffffffff, 0x0010000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
	0x3f8000003f800000, 0x3f7fffff00000000, 0x007fffff00000000, 0x4008000000000000
};

int main(void)
{
	int n = sizeof edge / sizeof edge[0];
	for (int i = 0; i < n; i++)
		for (int j = i % 19; j < n; j += 19) {
			ints(edge[i], edge[j]);
			reals(edge[i], edge[j]);
		}
	U s = 88172645463325252u;
	for (int i = 0; i < 4; i++) {
		U a, b;
		s ^= s << 13; s ^= s >> 7; s ^= s << 17;
		a = s;
		s ^= s << 13; s ^= s >> 7; s ^= s << 17;
		b = s >> (i * 21);
		ints(a, b);
		ints(a >> (i * 20), b);
		reals(a, s);
		/* exponents near each other */
		reals((a & 0x800fffffffffffff) | 0x4000000000000000, (s & 0x800fffffffffffff) | 0x3ff0000000000000);
	}
	if (bad) return 1;
	return (int)((sum ^ sum >> 32) % 199) + 2;
}
