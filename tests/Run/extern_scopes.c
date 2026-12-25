/* Declarations with linkage in inner blocks (C17 6.2.1p4, p7, 6.2.2p4, p5), before the
   object and the function are declared at file scope. */
static int count(int k)
{
	int r = k;
	{ extern int later; later++; r += later; }
	if (k > 1) { extern int later; int twice(int); r += twice(later); }
	for (int i = 0; i < 2; i++) {
		extern int later;
		later += i;
	}
	switch (k) {
	case 1: { extern int later; r += later; break; }
	default: r++;
	}
	return r;
}
int main(void)
{
	int a = count(1), b = count(2);
	extern int later;
	return a == 1 + 6 + 7 && b == 2 + 8 + 16 + 1 && later == 9 ? 0 : 1;
}
int later = 5;
int twice(int v) { return 2 * v; }
