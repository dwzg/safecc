/* A function with nine parameters whose addresses are all taken: too few are left
   for the structure (safecc.Front.Rewrite), so that it stays as it is. */
static int all(int a, int b, int c, int d, int e, int g, int h, int i, int j)
{
	int *p[9] = { &a, &b, &c, &d, &e, &g, &h, &i, &j }, s = 0;
	for (int k = 0; k < 9; k++) s = 2 * s + *p[k];
	return s;
}

int main(void) { return all(1, 0, 1, 0, 1, 0, 1, 0, 1) - 341; }
