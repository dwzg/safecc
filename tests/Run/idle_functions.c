/* Functions that a header declares and the program neither defines nor uses
   (C17 6.9p5): they are written as typedefs before the program gets its
   meaning (safecc.Front.Rewrite, idleUnit), so that their types are still
   checked. Those that are used, or named by anything else, stay. */
typedef unsigned long size;
struct file;
struct pair { int a, b; };
struct stat { int size; };
extern struct file *open_file(const char *restrict name, const char *restrict mode);
int print(const char *restrict format, ...);
int print(const char *restrict format, ...);
_Noreturn void quit(int status);
extern _Noreturn void stop(void);
void sort(void *base, size n, size width, int (*compare)(const void *, const void *));
struct pair divide(int a, int b);
struct unknown whole(struct unknown);
double sine(double), cosine(double x);
int lines(int a[static 2], int (*b)[3]);
int fast(register int x);
int nine(int a, int b, int c, int d, int e, int f, int g, int h, int i);
static int hidden(int);
/* defined below, and used before */
int used(int x);
/* not defined, and the same identifier is a member, a tag, a local object, a
   parameter, an object of a for statement */
int count(void);
int stat(const char *path, struct stat *s);
int local(void);
char *index(const char *s, int c);
int time(int *t);
int again(void);
enum e { ONE = 1 };
void level(enum e);

struct box { int count; };
static int last(int index, int (*time)(int stat)) { return index + time(0); }

int main(void)
{
	struct box b = { 2 };
	int local = 3, n = 0;
	(void)sizeof(struct pair);
	struct stat st = { 1 };
	for (int time = 0; time < 2; time++) st.size += time;
	{ int again = 1; st.size += again; }
more:
	b.count += used(local);
	if (n++ < 2) goto more;
	return b.count + st.size + last(1, used);
}

int used(int x) { return x + 1; }
