/* Pointers to arrays of unknown size (C17 6.7.6.2p4, 6.2.5p22): one points to an
   array of any size, whose type is compatible (6.7.6.2p6), so it is assigned,
   passed and returned (6.5.16.1p1, 6.5.2.2p7, 6.8.6.4p3), and gives the array when
   dereferenced (6.5.3.2p4), but neither its size nor the next array. */
int g[3] = { 1, 2, 3 };
int (*gp)[] = &g;
static int at(int (*a)[], int i) { return (*a)[i]; }
static int three(int (*a)[3]) { return (*a)[2] + (int)(sizeof *a / sizeof **a); }
typedef int (*row)[];
typedef int fn(row);
static row pick(int c, int (*a)[], row b) { return c ? a : b; }
struct s { int n; char (*text)[]; };
/* a function may be called through a type compatible with its own (6.5.2.2p9) */
static int via(fn *f, int (*a)[]) { return f(a); }

int main(void)
{
	int m[2] = { 10, 20 };
	int (*p)[] = &m;
	char w[] = "abc";
	struct s s = { 3, &w };
	int r = at(p, 1);                /* 20 */
	(*p)[0] = 4;
	r += m[0];                       /* 24 */
	p = &g;
	r += at(p, 2) + at(gp, 0);       /* 28 */
	r += three(p);                   /* 34 */
	r += (*pick(0, &g, &m))[1] - (*pick(1, &g, &m))[1]; /* 52 */
	r += (*s.text)[2] - 'a';         /* 54 */
	r += via((fn *)three, &g);  /* 60 */
	r += **p;                        /* 61 */
	r += _Generic(p, int (*)[3]: 2, default: 0);   /* 63: compatible (6.5.1.1p3) */
	return r;
}
