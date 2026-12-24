/* A negative long double converted to an unsigned type (C17 6.3.1.4p1): -1 is the first that it does not have. */
int main(void) { long double a[2] = {-0.75L, -1.0L}; unsigned long long x = 1; x += a[0] + 1; x = a[1]; return (int)(x & 1); }
