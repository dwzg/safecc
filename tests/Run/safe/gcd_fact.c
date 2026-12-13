int gcd(int a, int b) { while (b != 0) { int t = a % b; a = b; b = t; } return a; }
static unsigned fact(unsigned n) { unsigned r = 1; for (unsigned i = 2; i <= n; i++) r *= i; return r; }
int main(void) { int x = gcd(48, 18); unsigned f = fact(5); if (x == 6 && f == 120) return 0; return 1; }
