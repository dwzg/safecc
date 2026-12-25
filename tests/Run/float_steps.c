/* E1 op= E2 on floating objects where E1 changes a floating object itself
   (C17 6.5.16.2p3, 6.5.2.4p2): the implementation keeps the value of E2, and the
   old value of x++, in one object, so the order of the two matters. */
static double d[4] = { 1, 2, 3, 4 };
static float f[4] = { 1, 2, 3, 4 };
static long double l[4] = { 1, 2, 3, 4 };
static double five(void) { return 5.0; }
static int n = 4;

int main(void)
{
	double x = 1;
	d[(int)x++] *= 5.0;
	if (d[1] != 10 || x != 2) return 1;
	d[(int)x--] += 5.0;
	if (d[2] != 8 || x != 1) return 2;
	d[(int)++x] /= d[1] - 8;
	if (d[2] != 4 || x != 2) return 3;
	float y = 3;
	f[(int)y--] -= 5;
	if (f[3] != -1 || y != 2) return 4;
	long double z = 0;
	l[(int)z++] += l[3] * 2;
	if (l[0] != 9 || z != 1) return 5;
	int i = 0;
	d[i++] += five();
	d[(i = 3)] *= five();
	d[i > 2 ? --i : 0] -= 1.5;
	if (d[0] != 6 || d[3] != 20 || d[2] != 2.5 || i != 2) return 6;
	d[(int)(x = 1)] += i++ * 2.0;
	if (d[1] != 14 || i != 3 || x != 1) return 7;
	n *= 1.5;
	n -= five();
	return n != 1;
}
