/* pointers to two parameters of nine are subtracted (C17 6.5.6p9) */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j)
{
	int *p = &(i);
	return (int)(&j - p) + a + b + c + d + e + g + h;
}
int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9); }
