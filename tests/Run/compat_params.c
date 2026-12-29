/* Two function types are compatible if their parameters and return types are,
   which need not be the same types (C17 6.7.6.3p15, 6.7.6.1p2, 6.7.6.2p6): so the
   function may be declared, assigned and called with either (6.5.2.2p9, 6.5.16.1p1),
   and the declarations give the composite type (6.2.7p3). */
int sum(int (*a)[]);
int sum(int (*a)[3]);
int sum(int (*a)[3]) { return (*a)[0] + (*a)[1] + (*a)[2]; }

/* defined with a type that says less than the declaration before */
int last(int n, int (*a)[4]);
int last(int n, int (*a)[]) { return (*a)[n - 1]; }

/* a pointer to a function as parameter, with a prototype and without one */
int apply(int (*f)(), int x);
int twice(int x) { return 2 * x; }
int apply(int (*f)(int), int x) { return f(x); }

/* the return type */
int row[3] = { 5, 6, 7 };
int (*get(void))[];
int (*get(void))[3];
int (*get(void))[3] { return &row; }

/* pointers in the type of an object */
extern int (*p)[];
extern int (*p)[3];
int (*p)[3] = &row;
int size(void) { return (int)(sizeof *p / sizeof (*p)[0]); }

/* deeper: a function that takes such a function */
int call(int (*g)(int (*)[]), int (*a)[3]) { return g(a); }
int call(int (*)(int (*)[3]), int (*)[]);

/* functions of one type that say different sizes, called through a type that says none */
static int three(int (*a)[3]) { return (int)(sizeof *a / sizeof **a) + (*a)[0]; }
static int four(int (*a)[4]) { return (int)(sizeof *a / sizeof **a) + (*a)[3]; }

int main(void)
{
	int a[3] = { 1, 2, 3 }, b[4] = { 1, 2, 3, 4 };
	int (*q)(int (*)[]) = sum;
	int (*t[2])(int (*)[]) = { three, four };
	int (*(*h)(void))[] = get;
	if (sum(&a) != 6 || q(&a) != 6) return 1;
	if (last(4, &b) != 4) return 2;
	if (apply(twice, 4) != 8) return 3;
	if ((*get())[1] != 6 || (*h())[2] != 7 || sizeof *get() != sizeof row) return 4;
	if (size() != 3) return 5;
	if (call(sum, &a) != 6 || call(q, &a) != 6) return 6;
	if (t[0](&a) != 4 || t[1](&b) != 8) return 7;
	if (q != sum || (1 ? q : sum)(&a) != 6) return 8;
	return 42;
}
