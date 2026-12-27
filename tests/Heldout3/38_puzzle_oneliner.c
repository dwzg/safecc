/* small puzzles, smaller answers */
typedef unsigned u;

u q(u all, u c, u l, u r) {                             /* n queens */
    u n = 0, b;
    for (u f = c == all ? n++, 0 : all & ~(c | l | r); f; f ^= b)
        b = f & -f, n += q(all, c | b, (l | b) << 1, (r | b) >> 1);
    return n;
}

u collatz(unsigned long long n) { u s = 0; while (n > 1) n = n & 1 ? 3 * n + 1 : n / 2, s++; return s; }

u bits(u x) { return x ? 1 + bits(x & (x - 1)) : 0; }

u rev(u x) {
    x = x >> 1 & 0x55555555u | (x & 0x55555555u) << 1;
    x = x >> 2 & 0x33333333u | (x & 0x33333333u) << 2;
    x = x >> 4 & 0x0f0f0f0fu | (x & 0x0f0f0f0fu) << 4;
    x = x >> 8 & 0x00ff00ffu | (x & 0x00ff00ffu) << 8;
    return x >> 16 | x << 16;
}

u gray(u i) { return i ^ i >> 1; }

int roman(const char *s) {
    int t = 0, v, p = 0;
    for (; *s; t += v > p ? v - 2 * p : v, p = v, s++)
        v = *s == 'M' ? 1000 : *s == 'D' ? 500 : *s == 'C' ? 100 : *s == 'L' ? 50 : *s == 'X' ? 10 : *s == 'V' ? 5 : 1;
    return t;
}

int dow(int y, int m, int d) {                          /* 0 is Sunday */
    return y -= m < 3, (y + y / 4 - y / 100 + y / 400 + "032503514624"[m - 1] - '0' + d) % 7;
}

int ack(int m, int n) { return !m ? n + 1 : ack(m - 1, !n ? 1 : ack(m, n - 1)); }

int main(void) {
    u best = 0, at = 0, s, i, g = 0;
    char a[] = "a man a plan a canal panama", *p = a, *w = a, *e;

    for (i = 1; i < 10000; i++) (s = collatz(i)) > best ? best = s, at = i : 0;
    for (i = 1; i < 1024; i++) g += bits(gray(i) ^ gray(i - 1)) == 1;
    while ((*w = *p++)) w += *w != ' ';
    for (e = w, w = a; w < e && *w == *--e; w++) ;

    return q(255, 0, 0, 0) != 92 || best != 261 || at != 6171 || g != 1023 || w < e ? 1
         : (q(63, 0, 0, 0) + best + at + rev(0x12345678u) % 1000 + (u)roman("MCMXCIV") + (u)ack(2, 5)
            + (u)dow(2000, 2, 29) * 10) % 256;
}
