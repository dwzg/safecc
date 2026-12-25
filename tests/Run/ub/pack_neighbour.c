/* a function with more than eight parameters: each is an object of its own
   (C17 6.9.1p9), so there is none after `i` (6.5.6p8) */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j)
{
	int *q = &i;
	return q[1] + a + b + c + d + e + g + h + j;
}
int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9); }
