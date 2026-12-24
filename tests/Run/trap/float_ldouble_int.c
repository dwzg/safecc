/* A long double converted to int, which does not have its integral part (C17 6.3.1.4p1). */
int main(void) { long double q = 2147483648.0L; int x = (int)q; return x & 1; }
