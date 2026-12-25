/* As float_steps.c, where E2 calls a function, which may change the object that
   keeps the address of E1: outside the fragment of the surface semantics. */
static double d[4] = { 1, 2, 3, 4 };
static float f[4] = { 1, 2, 3, 4 };
static long double l[4] = { 1, 2, 3, 4 };
static double five(void) { double x = 3; d[(int)x++ - 3] *= 4.0; return x + 1; }

int main(void)
{
	double x = 2;
	d[(int)x--] += five();
	if (d[2] != 8 || x != 1 || d[0] != 4) return 1;
	d[(int)++x] /= five() - 3;
	if (d[2] != 4 || x != 2 || d[0] != 16) return 2;
	float y = 3;
	f[(int)y--] -= (float)five();
	if (f[3] != -1 || y != 2) return 3;
	long double z = 0;
	l[(int)z++] += five();
	return l[0] != 6 || z != 1;
}
