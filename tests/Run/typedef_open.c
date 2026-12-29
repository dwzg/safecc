/* A typedef name for an array type of unknown size (C17 6.7.6.2p4, 6.7.8p3):
   a parameter declared with it is a pointer (6.7.6.3p7), and the initializer of
   an object gives the size of that object, not of the type (6.7.9p22). */
struct p { int x, y; };
typedef int ints[];
typedef char text[];
typedef struct p pts[];
typedef int rows[][2];

static int total(ints a, int n) { int s = 0; while (n--) s += *a++; return s; }
static int len(const text s) { int n = 0; while (s[n]) n++; return n; }
static int cross(pts a) { return a->x * a[1].y; }
static int corner(rows m) { return m[1][1] + (sizeof *m == 2 * sizeof(int)); }

ints g = { 1, 2, 3 };
ints h = { 4, [4] = 5 };

int main(void)
{
	ints a = { 7 };
	text t = "four";
	rows m = { { 1, 2 }, { 3, 4 } };
	struct p q[2] = { { 2, 0 }, { 0, 3 } };
	if (sizeof g != 3 * sizeof(int) || sizeof h != 5 * sizeof(int)) return 1;
	if (sizeof a != sizeof(int) || sizeof t != 5 || sizeof m != 4 * sizeof(int)) return 2;
	/* 6 + 9 + 7 + 4 + 6 + 5 */
	return total(g, 3) + total(h, 5) + total(a, 1) + len(t) + cross(q) + corner(m);
}
