/* Conversions between floating and integer types in the safe profile (C17
   6.3.1.2, 6.3.1.4, 6.3.1.5), up to the last value that each type has. */
static double d = -2147483648.9, e = 4294967295.5, m = -0.9;
static float f = -128.9f, g = -9223372036854775808.0f;

int main(void)
{
	_Bool t = d;
	int i = d;
	unsigned u = e, z = m;
	signed char c = f;
	long long l = g;
	unsigned long long v = 18446744073709549568.0;
	if (!t || i != -2147483647 - 1 || u != 4294967295u || z != 0 || c != -128) return 1;
	if (l != -9223372036854775807 - 1 || v != 0xfffffffffffff800u) return 2;
	i = 16777217;
	l = 9007199254740993;
	if ((float)i != 16777216.0f || (double)l != 9007199254740992.0 || (double)u != 4294967295.0) return 3;
	return 31;
}
