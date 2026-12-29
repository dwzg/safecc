/* Functions with external linkage that have more than eight parameters (C17
   6.5.2.2p4, 6.9.1p9), and ones that are defined with an identifier list and
   parameters of narrow types (6.9.1p6, p10), in a program of one unit: no
   other unit can call them, so they are written as static ones are
   (safecc.Front.Rewrite, packUnit and oldUnit). */

int weigh(int a, int b, int c, int d, int e, int f, int g, int h, signed char i, unsigned short j);

/* each parameter is an object, which the function can change; the arguments are
   converted as by assignment */
int weigh(int a, int b, int c, int d, int e, int f, int g, int h, signed char i, unsigned short j)
{
	int s = 0;
	while (i < 3) { i++; s += j; }
	j += 65535;
	return s + i + j + a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h;
}

extern long long mix(long long a, int b, long long c, int d, int e, int f, int g, int h, long long i,
                     const int *p);

long long mix(long long a, int b, long long c, int d, int e, int f, int g, int h, long long i, const int *p)
{
	if (b == 0) return a + c + d + e + f + g + h + i + p[1];
	return mix(i, b - 1, a, d, e, f, g, h, c + 1, p + 1);
}

/* the address of the last parameter is taken, so it stays a parameter */
void put(int a, int b, int c, int d, int e, int f, int g, int h, int i, int *out)
{
	int *p = &i;
	*p += a + b + c + d + e + f + g + h;
	*out = i;
}

/* the promoted arguments are converted to the types of the parameters */
int narrow();
int narrow(c, s, b)
	char c;
	short s;
	_Bool b;
{
	c++;
	return c * 10 + s + b;
}

int main(void)
{
	static const int t[5] = { 1, 2, 3, 4, 5 };
	char c = 4;
	short s = 7;
	_Bool b = 1;
	int r;
	put(1, 1, 1, 1, 1, 1, 1, 1, 2, &r);
	if (r != 10) return 1;
	if (weigh(1, 1, 1, 1, 1, 1, 1, 1, 257, 65546) != 20 + 3 + 9 + 36) return 2;
	if (mix(1LL << 40, 3, 5, 1, 1, 1, 1, 1, -(1LL << 40), t) != 8 + 5 + 5) return 3;
	if (narrow(c, s, b) != 58) return 4;
	return 42;
}
