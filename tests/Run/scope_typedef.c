/* What a parameter list declares is in scope in the body of the definition, for
   the parser and for the elaborator (C17 6.2.1p4): T names an enumeration
   constant in f and g, and the type elsewhere. */
typedef char T;

static int f(enum { T = 6 } e)
{
	int x = 5;
	{ T * x; x = 0; }
	return x + T + e;
}

static int g(int a, enum { T } e, int b[sizeof(T)])
{
	return T + sizeof(T) + a + (b == 0) + e;
}

int main(void)
{
	T x[3];
	if (sizeof(enum { T = 9 }) != sizeof(int) || T != 9)
		return 1;
	else if (f(1) != 7)
		return 2;
	if (g(2, 0, 0) != (int)sizeof(int) + 3)
		return 3;
	while (sizeof(enum { T = 9 }) == 1) ;
	T c = 3;
	return sizeof x + c != 6;
}
