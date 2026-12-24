/* Several operations on floating types in one expression (C17 6.5p2, 6.5p3,
   6.5.16.2p3): assignments to different objects, also as arguments of a call,
   and calls that compute with floating types themselves. */
static double g;
static float w[3];
static double add(double a, double b) { g += 0.5; return a + b; }
static int sum(int a, int b) { return a * 10 + b; }

int main(void)
{
	double x = 1, y = 2;
	float z = 0.25f;
	int i = 1;
	if (add(x += 1, y *= 3) != 8 || x != 2 || y != 6) return 1;
	if ((x += 1) + (y -= 1) != 8) return 2;
	x += (y += z += 0.75f);
	if (x != 9 || y != 6 || z != 1) return 3;
	x -= add(add(1, 2), add(3, 4));
	if (x != -1 || g != 2) return 4;
	w[1] = w[2] = 2.5f;
	w[1] += w[0] -= w[2];
	if (w[0] != -2.5f || w[1] != 0) return 5;
	if (sum(i += 1.5, w[0]++ < -1) != 21 || w[0] != -1.5f) return 6;
	x = (y = 3, y + 1);
	if (x++ * y-- != 12 || x != 5 || y != 2) return 7;
	g = 0;
	g += add(g, 1);
	return g == 1.5 ? 42 : 8;
}
