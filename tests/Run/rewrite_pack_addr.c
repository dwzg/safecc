/* Functions with more than eight parameters whose addresses some of the
   parameters have taken (C17 6.5.3.2, 6.9.1p9): such a parameter is an object of
   its own, the others go into the structure (safecc.Front.Rewrite). */
static int through(int a, int b, int c, int d, int e, int g, int h, int i, int j)
{
	int *q = &a, *r = &i;
	*q += 1;
	*r += 1;
	i++;
	j = j * 2;
	return a + b + c + d + e + g + h + i + j;
}

/* each call has parameters of its own (6.2.4p6) */
static int nested(int n, int b, int c, int d, int e, int g, int h, int i, int *j)
{
	if (n == 0) return *j + i;
	int l = i + 1;
	return nested(n - 1, b, c, d, e, g, h, l, j == 0 ? &l : j);
}

/* the bytes of a pointer, passed as unsigned char (6.2.6.1p4) */
static int *bytes(int a, int b, int c, int d, int e, int g, int h, int i,
	unsigned char *s, unsigned char x0, unsigned char x1)
{
	int *p;
	unsigned char *q = (unsigned char *)&p;
	for (unsigned k = 0; k < sizeof p; k++) q[k] = s[k];
	q[0] = x0;
	q[1] = x1;
	return p;
}

int main(void)
{
	if (through(1, 2, 3, 4, 5, 6, 7, 8, 9) != 57) return 1;
	if (nested(3, 2, 3, 4, 5, 6, 7, 8, 0) != 20) return 2;
	int y = 7, *py = &y;
	unsigned char *s = (unsigned char *)&py;
	if (*bytes(1, 2, 3, 4, 5, 6, 7, 8, s, s[0], s[1]) != 7) return 3;
	return 0;
}
