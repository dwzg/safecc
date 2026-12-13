/* A pseudo-random sequence kept in an object of static storage duration,
   and a counter of calls. */
static unsigned state = 12345u;
static int calls;

static unsigned step(void) {
    calls++;
    state = state * 1103515245u + 12345u;
    return (state >> 16) & 0x7fff;
}

static int collatz(int n) {
    static int longest;
    int len = 0;
    while (n != 1) {
        n = n % 2 == 0 ? n / 2 : 3 * n + 1;
        len++;
    }
    if (len > longest) longest = len;
    return longest;
}

int main(void) {
    unsigned acc = 0;
    int best = 0;
    for (int i = 0; i < 50; i++) {
        acc ^= step();
        best = collatz((int)(acc % 97u) + 1);
    }
    return (int)((acc + (unsigned)best + (unsigned)calls) & 127u);
}
