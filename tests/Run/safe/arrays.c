/* Arrays of integers of static storage duration (C17 6.2.5p20, 6.7.9p10):
   a sieve, a histogram, and a ring buffer. */
static unsigned char sieve[100];
static int hist[8];
long ring[4] = {3, 1, 4, 1};
static unsigned head;

static int primes(void) {
    int n = 0;
    for (int i = 2; i < 100; i++) {
        if (sieve[i] == 0) {
            n++;
            for (int j = i * 2; j < 100; j += i) sieve[j] = 1;
        }
    }
    return n;
}

static void push(long v) {
    ring[head] = v;
    head = (head + 1) % 4;
}

int main(void) {
    int n = primes();
    for (int i = 0; i < 100; i++) hist[i % 8] += sieve[i];
    for (int i = 0; i < 6; i++) push(i * 10);
    long s = 0;
    for (unsigned char k = 0; k < 4; k++) s += ring[k];
    hist[7]++;
    hist[hist[7] % 8] -= 2;
    /* an index that is a constant needs no check; `*(a + 1)` is `a[1]`
       (C17 6.5.2.1p2) */
    s += *(ring + 1) - 2[ring];
    return (n + hist[0] + hist[3] + (int)s) & 127;
}
