/* The operators of 64-bit integers (C17 6.5): on RV32 each is a call of a
   function on pairs of words. */
static long long g = -5;
static unsigned long long h = 0x123456789abcdefULL;
static long long tab[4] = { 1, -2, 3000000000LL, -4000000000LL };

static long long poly(long long x, int n) {
    long long r = 0;
    while (n-- > 0) r = r * x + n;
    return r;
}

static unsigned long long mixu(unsigned long long a, unsigned b) {
    a ^= a >> 29;
    a *= 0xbf58476d1ce4e5b9ULL;
    a += b;
    a = a << 7 | a >> 57;
    return a;
}

int main(void) {
    long long x = 1000000007LL;
    long long y = x * x - 3;
    long long q = y / 12345, r = y % 12345;
    unsigned long long u = mixu(h, 17);
    int s = 0;
    g += tab[2] + tab[3];
    g -= 1;
    x++;
    --y;
    s += (q * 12345 + r + 1 == y + 1);
    s += 2 * (g < tab[1]);
    s += 4 * (u > h) + 8 * (u != 0);
    s += 16 * (poly(3, 5) == 58);
    s += 32 * ((y >> 40) == 909494 && (x & 0xff) == 8);
    s += 64 * ((int)(u % 3) < 3 && -x < 0 && ~u != u);
    s += (int)((h << 3) >> 60);
    return s;
}
