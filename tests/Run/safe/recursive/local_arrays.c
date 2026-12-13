/* Arrays of integers of automatic storage duration (C17 6.2.4p6): each
   call and each entry of a block has its own. An initialiser assigns
   every element (C17 6.7.9p19, p21), a string its characters (p14), and
   assignments to each element by a constant index do the same. */
static int digits(unsigned x, int base) {
    unsigned char d[32] = {0};
    int n = 0;
    do { d[n++] = (unsigned char)(x % (unsigned)base); x /= (unsigned)base; } while (x);
    int sum = 0;
    for (int i = 0; i < n; i++) sum += d[i];
    return sum;
}

static int fib(int n) {
    long f[3];
    f[0] = 0;
    f[1] = 1;
    f[2] = 1;
    for (int i = 2; i <= n; i++) {
        f[2] = f[0] + f[1];
        f[0] = f[1];
        f[1] = f[2];
    }
    return (int)(f[1] % 1000);
}

static int rec(int depth) {
    int a[4] = {depth, depth + 1};
    if (depth > 0) a[2] = rec(depth - 1);
    a[3] += a[2] + a[0];
    return a[3] + a[1];
}

int main(void) {
    char s[] = "safe";
    int t = 0;
    for (int i = 0; s[i]; i++) t += s[i] - 'a';
    int total = 0;
    for (int k = 0; k < 3; k++) {
        short w[2] = {(short)k, (short)(k * k)};
        _Bool b[3] = {1, 0, k > 1};
        total += w[0] + w[1] + b[2];
    }
    return (digits(1234567u, 10) + digits(255u, 2) + fib(20) + rec(5) + t + total) & 127;
}
