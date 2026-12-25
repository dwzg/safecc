/* What the parameters of a function definition declare has the scope of its body (C17
   6.2.1p4), and a parameter is in scope from the end of its declarator on (6.2.1p7). */
struct s { char c; };
typedef char T1;
char T;

static int tag(struct s { int a, b; } *p) { return sizeof(struct s) + !p; }
static int constant(enum { A = 7 } e) { return A + e; }
enum { A = 3 };
static int later(struct s { int a, b; } *p, struct s *q) { struct s x = { 1, 2 }; q = &x; p = q; return p->b * 10 + sizeof(struct s); }
static int inc(int x) { return x + 1; }
/* the parameters of `ptr` are those of the inner list */
static int (*ptr(struct s { int a, b; } *p))(int) { return sizeof(struct s) == 8 && !p ? inc : 0; }
static int hidden(enum { B = 2 } e) { { int B = 3; e = B; } return e * 10 + B; }
static int completed(struct t *p) { struct t { int a, b; }; struct t x = { 3, 4 }; p = &x; return p->b; }
static int only(int (*g)(struct s { int a, b; } *)) { return sizeof(struct s) + !g; }
static int size(int n, char (*p)[sizeof(struct u { int x, y; })]) { return sizeof(struct u) + sizeof *p + n; }
static int labels(struct s { int a, b; } *p) { goto L; L: if (p) return 1; else return sizeof(struct s); }

static int name(int T, char (*p)[sizeof T]) { return sizeof *p + T; }
static int fresh(int x, char (*p)[sizeof x]);
static int fresh(int y, char (*p)[4]) { return sizeof *p + y; }
static int adjusted(short a[3], char (*p)[sizeof a]) { return sizeof *p == sizeof(short *) && !a; }
static int hides(int M, int (*A)[2], char (*p)[sizeof *A]) { return sizeof *p + M + !A; }
static int inner(int n, int (*g)(char (*)[sizeof n], short n, char (*)[sizeof n]), char (*p)[sizeof n]) { return sizeof *p + n + !g; }
static int with_tag(struct v { int a, b; } *q, char (*p)[sizeof *q + sizeof(struct v)]) { return sizeof *p + !q; }

int main(void)
{
	char a[4];
	if (tag(0) != 9 || sizeof(struct s) != 1 || constant(0) != 7 || A != 3) return 1;
	if (later(0, 0) != 28 || ptr(0)(5) != 6 || hidden(0) != 32 || completed(0) != 4) return 2;
	if (only(0) != 2 || size(1, 0) != 17 || labels(0) != 8) return 3;
	if (name(0, 0) != 4 || fresh(1, &a) != 5 || adjusted(0, 0) != 1 || hides(1, 0, 0) != 10) return 4;
	if (inner(1, 0, 0) != 6 || with_tag(0, 0) != 17) return 5;
	return (T1)T;
}
