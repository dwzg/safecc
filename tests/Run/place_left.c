/* An assignment in the lvalue of an assignment to a bit-field, or of a compound
   assignment (C17 6.5.16p3, 6.5.16.2p3): each object is determined once, and
   the one on the left before it is stored through. */
struct b { unsigned n : 12, w : 4; };
struct in { int id; struct b b; struct b *to; };
static struct in g[3];
static struct b v[10], *pv[2] = {&v[8], &v[9]};
static double d[4] = {1, 2, 3, 4};
static int calls;
static struct b *at(int i) { calls++; v[0].n = 5; return &v[i]; }
static int bump(int *p) { ++*p; return 2; }

int main(void)
{
	g[0].to = &g[1].b;
	g[1].to = &g[2].b;
	g[(v[7].n = 1)].to->n = 77;
	if (g[2].b.n != 77 || v[7].n != 1) return 1;
	pv[v[7].n]->n = 5;
	pv[v[7].n--]->n += 6;
	if (v[9].n != 11 || v[7].n != 0) return 2;
	g[0].to++->n = 9;
	if (g[1].b.n != 9 || g[0].to != &g[1].b + 1) return 3;
	pv[(v[6].n += 1)]->w = pv[(v[5].n = 0)]->w = 7;
	if (v[9].w != 7 || v[8].w != 7 || v[6].n != 1 || v[9].n != 11) return 4;
	/* a call in the lvalue, which assigns to a bit-field too */
	calls = 0;
	at(3)->n = at(4)->n = 2049;
	if (v[3].n != 2049 || v[4].n != 2049 || v[0].n != 5 || calls != 2) return 5;
	at(3)->n += at(4)->n++;
	if (v[3].n != 2 || v[4].n != 2050 || calls != 4) return 6;
	/* a compound assignment of a floating type */
	double *p = d;
	*(p += 1) += 0.5;
	if (d[1] != 2.5 || p != d + 1) return 7;
	d[(v[2].n = 3)] *= d[(v[1].n = 2)] -= 1;
	if (d[2] != 2 || d[3] != 8 || v[2].n != 3 || v[1].n != 2) return 8;
	int i = 1;
	d[bump(&i)] /= 4;
	*++p -= 1;
	if (i != 2 || d[2] != -0.5 || p != d + 2) return 9;
	return 64;
}
