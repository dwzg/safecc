/* What the declarations of one object, and of parameters, may say in scopes of
   their own: the size of an array in one block only (C17 6.2.7p4), the same name
   of a parameter in a prototype inside another (6.2.1p4), and restrict on
   pointers to objects, by a typedef name too (6.7.3p2, p9). */
int f(void)
{
	extern int a[3];
	return a[0] + (int)(sizeof a / sizeof a[0]);
}
extern int a[];
int g(void)
{
	extern int a[3];
	{
		extern int a[];
		return a[2] + (int)(sizeof a / sizeof a[0]);
	}
}
int *h(void) { return a; }
int a[3] = { 1, 2, 3 };
int i(void) { return (int)(sizeof a / sizeof a[0]); }

int k(int a, int (*b)(int a, int b));
int (*l(int a))(int a);
typedef int *T;
typedef int *A[2];
static int m(T restrict p, int q[restrict 2], void *restrict v) { return *p + q[1] + (v == 0); }

int main(void)
{
	int x = 1, b[2] = { 1, 2 };
	T restrict q = &x;
	restrict A r = { &x, b };
	int (*restrict c)[2] = &b;
	struct unknown *restrict s = 0;
	int (**restrict pf)(int) = 0;
	if (f() != 4 || g() != 6 || h()[1] != 2 || i() != 3) return 1;
	return m(q, b, 0) + *r[1] + (*c)[1] + (s == 0) + (pf == 0) - 9;
}
