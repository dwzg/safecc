/* A NaN of the type long double converted to unsigned (C17 6.3.1.4p1). */
int main(void) { long double z = 0; unsigned u = (unsigned)(z / z); return u & 1; }
