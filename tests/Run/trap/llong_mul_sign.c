/* A product of long long one beyond the least value (C17 6.5p5). */
long long a = 4611686018427387905LL, b = -2;
int main(void) { long long y = a * b; return (int)(y & 1); }
