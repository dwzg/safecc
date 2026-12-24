/* The square root by Newton's method, in the safe profile. */
static double root(double x)
{
	double r = x > 1 ? x : 1;
	for (int i = 0; i < 3; i++) {
		double next = 0.5 * (r + x / r);
		if (next == r) break;
		r = next;
	}
	return r;
}

int main(void) { return (int)(root(2) * 100); }
