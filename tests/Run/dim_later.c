/* Arrays at file scope that are declared without a size, used, and completed
   later (C17 6.2.5p22, 6.2.7p4, 6.9.2p2): the first declaration gets the size
   (safecc.Front.Rewrite, dimUnit). */
struct op { const char *name; int (*run)(int); };
typedef int row[2];

extern const struct op ops[];
extern const char *const names[];
extern int counts[], grid[][3];
int fill[];
extern row rows[];
int one[];
extern int size[];

static int find(char c)
{
	int i = 0;
	while (ops[i].name && ops[i].name[0] != c) i++;
	return i;
}
static int sum(void) { int s = 0; for (int i = 0; i < 4; i++) s += counts[i] + *(fill + i); return s + grid[1][2] + rows[1][0]; }
static void set(int *p) { *p += 5; one[0] = 3; }
static int inc(int x) { return x + 1; }
static int dbl(int x) { return 2 * x; }

const struct op ops[] = { { "inc", inc }, { "dbl", dbl }, { 0, 0 } };
const char *const names[] = { "zero", "one", ("two") };
int counts[4] = { 1, 2 };
extern int counts[];
int grid[][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
int fill[] = { 1, 1, (1), 1 };
row rows[] = { { 7, 8 }, { 9 } };
enum { SIZE = 2 };
int size[SIZE] = { 1, 1 };

int main(void)
{
	set(counts + 3);
	int s = sizeof ops / sizeof ops[0] + sizeof names / sizeof *names + sizeof counts / sizeof(int) + sizeof fill / sizeof(int);
	return ops[find('d')].run(sum()) + ops[find('i')].run(one[0]) + s + names[2][0] - 't' + size[1];
}
