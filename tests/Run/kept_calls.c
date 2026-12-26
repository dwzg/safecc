/* Assignments that keep an address while their right operand runs: calls on both sides,
   assignments nested in right operands, and recursion through either operand (C17
   6.5.16p3, 6.5.16.2p3: the left operand is evaluated once). */
struct s { int pad; unsigned g : 7; int h : 6; };

static double a[4], b[4], c[4];
static float f4[4];
static struct s S[4], T[4];
static int log_[64], n;
static int note(int x) { log_[n++] = x; return x; }
static int f(void) { return note(1); }
static int g(void) { return note(2); }
static int h(void) { return note(3); }
static struct s *sel(int i) { note(10 + i); return &S[i]; }

static void reset(void)
{
	for (int i = 0; i < 4; i++) {
		a[i] = i + 1; b[i] = 10 * (i + 1); c[i] = 100 * (i + 1); f4[i] = i + 0.5f;
		S[i].g = i; S[i].h = -i; T[i].g = 2 * i; T[i].h = i;
	}
	n = 0;
}
/* what is called assigns to the same objects, in the same way */
static double same(void) { a[f()] += b[g()] += 1; return a[1]; }
static int bits(void) { sel(1)->g = sel(2)->g + 1; return S[1].g; }

/* recursion through the right operand, and through the left one: each call has its own
   address */
static double right(int d) { double x[2] = { d, d }; if (d == 0) return 1; x[note(d) & 1] += right(d - 1); return x[d & 1]; }
static int left(int d) { double x[8] = { 0 }; if (d == 0) return 0; x[left(d - 1) + 1] += f() * 2 + d; return (int)x[d] == 2 + d ? d : -100; }
static int both(int d)
{
	double x[4] = { 1, 1, 1, 1 };
	if (d == 0) return 0;
	x[both(d - 1) & 3] += x[(both(d - 1) + 1) & 3] *= both(d - 1) + 2;
	return (int)(x[0] + x[1] + x[2] + x[3]);
}

int main(void)
{
	double r;
	reset();
	a[f()] += g();
	if (a[1] != 4 || n != 2) return 1;
	reset();
	sel(1)->g = sel(3)->g;
	sel(2)->h += sel(3)->h;
	if (S[1].g != 3 || S[2].h != -5 || n != 4) return 2;
	reset();
	r = (a[f()] = b[g()] += c[h()]++);
	if (r != 430 || a[1] != 430 || b[2] != 430 || c[3] != 401 || n != 3) return 3;
	/* depth 2 to 4, on objects and on bit-fields */
	reset();
	a[f()] += b[g()] *= c[h()] -= a[f()];
	if (c[3] != 398 || b[2] != 11940 || a[1] != 11942) return 4;
	reset();
	a[f()] += b[g()] += c[h()] += a[g()] += f();
	if (a[2] != 4 || c[3] != 404 || b[2] != 434 || a[1] != 436) return 5;
	reset();
	sel(1)->g += T[g()].g += sel(3)->g += f();
	if (S[3].g != 4 || T[2].g != 8 || S[1].g != 9) return 6;
	reset();
	S[f()].g = a[g()] += f4[h()] *= T[f()].h + g();
	if (f4[3] != 10.5f || a[2] != 13.5 || S[1].g != 13) return 7;
	/* in the left operand, and in arguments of its calls */
	reset();
	a[note((int)(b[f()] -= g()) - 17)] += c[note((int)(f4[f()] += 0.5f + h() - 2))];
	if (b[1] != 18 || f4[1] != 3 || a[1] != 402) return 8;
	/* the callee does the same to the same objects */
	reset();
	a[f()] += same();
	if (b[2] != 31 || a[1] != 33 + 33) return 9;
	reset();
	sel(1)->h = bits() + sel(3)->g;
	if (S[1].g != 3 || S[1].h != 6) return 10;
	reset();
	if (right(5) != 16 || left(5) != 5 || both(2) != 21) return 11;
	return 0;
}
