/* the same where the address of each parameter is taken, so that none can be
   passed in a structure of the source (C17 6.5.6p8, 6.9.1p9) */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j)
{
	int *p[9] = { &a, &b, &c, &d, &e, &g, &h, &i, &j };
	return p[7][1] + *p[8];
}
int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9); }
