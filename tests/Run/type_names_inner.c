/* Types that expressions write with array declarators and names that the
   function declares itself (C17 6.7.7, 6.2.1p4): they stay as they are
   (safecc.Front.Rewrite, typeUnit), and the compiler takes them. */
typedef int T;
struct ops { int a, b; };
enum { N = 3 };
static int outer(void) { return sizeof(T[5]) + sizeof(struct ops[N]); }
static int inner(void)
{
	typedef signed char T;
	struct ops { char c[3]; };
	struct ops v[2] = { { { 1, 2, 3 } }, { { 4, 5, 6 } } };
	struct ops *p = v;
	return sizeof(T[5]) + (*(struct ops (*)[2])p)[1].c[2];
}
int main(void) { return outer() - inner(); }
