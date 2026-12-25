/* Alignment specifiers on several declarations of one object (C17 6.7.5p6, p7): the
   definition has one, another declaration has the same alignment or none. */
struct s { char c[3]; };

extern _Alignas(16) char a[];
extern _Alignas(double) char b;
extern struct s c;
_Alignas(16) int tent;

char pad1 = 1;
_Alignas(16) char a[5] = { 1, 2, 3 };
char pad2 = 2;
_Alignas(8) char b = 4;
char pad3 = 3;
_Alignas(8) struct s c = { { 5, 6, 7 } };
extern char a[];
extern _Alignas(8) struct s c;
_Alignas(16) int tent;
static _Alignas(8) char inner;
static _Alignas(8) char inner = 8;

static int off(const void *p, int n) { return (int)((unsigned long)p % n); }

int main(void)
{
	extern char b;
	if (off(a, 16) || off(&b, 8) || off(&c, 8) || off(&tent, 16) || off(&inner, 8)) return 1;
	if (sizeof a != 5 || a[2] != 3 || b != 4 || c.c[2] != 7 || tent != 0 || inner != 8) return 2;
	return pad1 + pad2 + pad3 == 6 ? 0 : 3;
}
