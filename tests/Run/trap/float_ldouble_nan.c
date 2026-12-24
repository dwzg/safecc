/* A NaN converted to long long (C17 6.3.1.4p1). */
int main(void) { long double z = 0; long long x = (long long)(z / z); return (int)(x & 1); }
