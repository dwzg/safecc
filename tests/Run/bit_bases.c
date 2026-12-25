/* Bit-fields of structures that an expression with side effects designates
   (C17 6.5.16p3, 6.5.16.2p3, 6.5.2.4p2): it is evaluated once. */
struct s { unsigned f : 13, g : 9; int h : 6; _Bool on : 1; };
static struct s a[8] = { { 1 }, { 20 }, { 300 } };
static int calls;

/* a function that uses bit-fields itself, and so the objects in which the
   implementation keeps an address and a value */
static struct s *sel(unsigned i)
{
	calls++;
	a[calls & 1 ? 6 : 7].g += 2;
	return &a[i & 7];
}
static int count(struct s *p) { p->h--; return p->h; }

int main(void)
{
	unsigned i = 1, k = 3;
	a[i++].f = 3;
	a[i++].f = 40;
	a[--i].f += 5;
	a[i++].f++;
	++a[i--].f;
	if (a[1].f != 3 || a[2].f != 46 || a[3].f != 1 || i != 2) return 1;
	/* read */
	int x = a[i++].f + a[k--].f;
	if (x != 47 || i != 3 || k != 2) return 2;
	x = a[(i ? 1 : 0)].f * 100 + a[(i, 2)].f + a[i && k].f;
	if (x != 349) return 3;
	/* through a function */
	sel(4)->f = 7;
	sel(4)->f += a[1].f * 2;
	sel(4)->g = a[4].f + k;
	(*sel(5)).h--;
	x = sel(4)->g-- - sel(5)->h;
	if (a[4].f != 13 || a[4].g != 14 || x != 16 || a[5].h != -1 || calls != 6) return 4;
	/* the function changes a bit-field that shares bytes with another */
	sel(6)->on = 1;
	if (a[6].g != 8 || a[7].g != 6 || !a[6].on || calls != 7) return 5;
	/* one found through another */
	a[0].f = 2;
	a[a[a[0].f].f & 1].g = 5;
	a[a[1].f - 1].g = a[a[0].f].f;
	if (a[0].g != 5 || a[2].g != 46) return 6;
	i = 0;
	x = a[a[i++].f].g;
	a[i += 2].h = -3;
	a[(k = 5)].h = count(&a[i]) * 2;
	if (x != 46 || a[3].h != -4 || a[5].h != -8 || i != 3 || k != 5) return 7;
	struct s *p = a;
	p++->f = 9;
	(p += 2)->f |= 256;
	x = (p--)->f;
	if (a[0].f != 9 || x != 257 || p != a + 2 || -a[-(int)i + 3].f != -9) return 8;
	return 0;
}
