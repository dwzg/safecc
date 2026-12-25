/* Values of floating types assigned to bit-fields (C17 6.5.16.1p2, 6.3.1.4p1,
   6.3.1.2; 6.5.16.2p3): the bit-field is evaluated once. */
struct s { unsigned f : 7; int g : 9; _Bool on : 1; long long h : 40; float q; int n; };
static struct s s = { 4, -6, 1, 7, 1.5f, 4 }, a[4], *p = &s;
static int calls;
static struct s *sel(int i) { calls++; a[3].f *= 1.5; return &a[i]; }
static double half(void) { calls++; s.g += 0.75f; return 0.5; }
static int inc(int *x) { return ++*x; }

int main(void)
{
	int i = 0;
	/* simple assignment: towards zero */
	s.f = 3.99;
	p->g = -2.75f;
	a[i++].h = 1e11L;
	if (s.f != 3 || s.g != -2 || a[0].h != 100000000000LL || i != 1) return 1;
	/* compound assignment, in the common real type */
	s.f *= 2.5;
	p->g -= 1.5f;
	s.h /= 2.0L;
	s.n *= 1.5;
	if (s.f != 7 || s.g != -3 || s.h != 3 || s.n != 6) return 2;
	a[i++].f += 3.7;
	a[--i].f *= s.q;
	if (a[1].f != 4 || i != 1) return 3;
	/* _Bool: whether it compares unequal to 0 */
	s.on = 0.25;
	if (s.on != 1) return 4;
	s.on *= 0.25;
	if (s.on != 1) return 5;
	s.on -= 1.0;
	if (s.on != 0) return 6;
	/* calls on one side or the other */
	a[3].f = 4;
	sel(2)->f = 9.5;
	sel(2)->f /= 2.0f;
	if (a[2].f != 4 || a[3].f != 9 || calls != 2) return 7;
	s.g = 10.0;
	s.f *= half();
	p->h += half() * 9;
	if (s.f != 3 || s.g != 10 || s.h != 7 || calls != 4) return 8;
	a[inc(&i) - 2].h -= 0x1p32;
	if (a[0].h != 95705032704LL || i != 2) return 9;
	/* the value of the assignment, and a floating value from a bit-field */
	s.q = (a[0].g = -7.9) / 2.0f;
	s.q += s.f;
	return s.q == -0.5f ? 0 : 10;
}
