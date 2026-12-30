/* Enumeration constants in the sizes of arrays in type names (C17 6.7.7, 6.7.6.2p1,
   6.7.2.2p3). */
enum { N = 4, M };
typedef enum color { RED = 2, BLUE = N * 2 } color;
int size(void) { return (int)(sizeof(int[N]) / sizeof(int)); }
int rows(void *p) { return (*(int (*)[M])p)[RED]; }
int choose(void) { int a[4]; return _Generic(&a, int (*)[M]: 1, int (*)[N]: 2, default: 3); }
int sum(void) { return (int)sizeof(char[N][BLUE]) + (int)_Alignof(long[RED]) / 4; }
int call(void) { static const color c[] = { RED, BLUE }; return (int)(sizeof c / sizeof(color[1])) + c[1]; }
enum { L = sizeof(char[N]) + M };
int main(void)
{
	int m[2][M] = { { 1, 2, 3 }, { 4, 5, 6 } };
	if (size() != 4) return 1;
	if (rows(m[1]) != 6) return 2;
	if (choose() != 2) return 3;
	if (sum() != 32 + (int)_Alignof(long) / 4) return 4;
	if (call() != 10) return 5;
	if (L != 9) return 6;
	return 42;
}
