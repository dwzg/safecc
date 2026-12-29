/* A function with more than eight parameters that another unit calls: both
   have to pass the arguments in the same way (C17 6.5.2.2, 6.2.7p2), so
   its last parameters are not written as a structure here
   (safecc.Front.Rewrite, packUnit). */
int many(int a, int b, int c, int d, int e, int f, int g, int h, signed char i, unsigned short j)
{
	i++;
	return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j;
}

int here(void) { return many(1, 0, 0, 0, 0, 0, 0, 0, 257, 65537); }
