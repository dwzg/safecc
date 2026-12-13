/* switch (C17 6.8.4.2): labels, fall through, break and continue, a
   block at a label, nested in a loop, and with no matching label. */
static int classify(int x) {
    int r;
    switch (x) {
    case 0: r = 10; break;
    case 1:
    case 2: r = 20; break;
    case -3: { int t = x * 2; r = t; break; }
    default: r = 99;
    }
    return r;
}
static int fall(int x) {
    int n = 0;
    switch (x) {
    case 3: n++;
    case 2: n++;
    case 1: n++;
    }
    return n;
}
static int loop(int n) {
    int s = 0;
    for (int i = 0; i < n; i++) {
        switch (i % 4) {
        case 0: continue;
        case 1: s += 1; break;
        case 2: return s + 100;
        default: s += 7;
        }
        s++;
    }
    return s;
}
static unsigned char kind(unsigned char c) {
    switch (c) {
    case 'a': case 'e': case 'i': case 'o': case 'u': return 1;
    case ' ': return 2;
    }
    return 0;
}
static long big(long v) {
    switch (v) {
    case 1L << 20: return 1;
    case -5: return 2;
    default: return 3;
    }
}
int main(void) {
    int r = classify(0) + classify(1) + classify(2) + classify(-3) + classify(50);
    r += fall(3) + fall(2) + fall(1) + fall(0);
    r += loop(2) + loop(9);
    r += kind('e') + kind(' ') + kind('z');
    r += (int)(big(1L << 20) + big(-5) + big(0));
    switch (r) { }
    switch (r) { default: ; }
    return r & 127;
}
