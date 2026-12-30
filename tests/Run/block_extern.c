/* Declarations of objects with extern in a block (C17 6.2.2p4): they denote the
   object of file scope, also where an inner declaration hides it (6.2.1p4). */
typedef int T;
T v = 5;
static int s = 7;
const int k = 3;
int a[3] = { 1, 2, 3 };
struct p { int x, y; } pt = { 8, 9 };
int *q = &v;
static int hidden(int v) { { extern int v; v += 1; } return v; }
static int typedefs(void) { typedef long T; T w = 1; { extern int v; w += v; } return (int)w; }
static int linkage(void) { extern int s; s++; return s; }
static int types(void)
{
	extern const int k;
	extern int a[3];
	extern struct p pt;
	extern int *q;
	int n = (int)(sizeof a / sizeof a[0]);
	return k + a[2] + pt.y + *q + n;
}
static int *address(void) { extern int v; static int *r = &v; return r; }
static int twice(void) { extern int v; extern int v; { int v = 1; { extern int v; v = 40; } } return v; }
static int jump(void) { int n = 0; goto in; { extern int v; n = 100; in: n += v; } return n; }
int main(void)
{
	if (hidden(2) != 2 || v != 6) return 1;
	if (typedefs() != 7) return 2;
	if (linkage() != 8 || s != 8) return 3;
	if (types() != 3 + 3 + 9 + 6 + 3) return 4;
	if (address() != &v) return 5;
	if (twice() != 40 || v != 40) return 6;
	for (int i = 0; i < 2; i++) { extern int v; v++; }
	if (jump() != 42) return 7;
	return v;
}
