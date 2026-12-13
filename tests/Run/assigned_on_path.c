/* Objects that are read only on paths where they have been assigned,
   though the compiler cannot see it (C17 6.2.4p6, 6.3.2.1p2): an object
   of automatic storage duration without an initialiser may sit in a
   register that still holds a value of the caller, a struct value
   included, on the paths the program never takes. */
struct pair { long a, b; };

static struct pair make(long a, long b) {
    struct pair p = {a, b};
    return p;
}

static int pick(int c) {
    int x;
    if (c) x = 7;
    if (c) return x;
    return 1;
}

static int *choose(int c, int *p) {
    int *q;
    if (c) q = p;
    if (c) return q;
    return p;
}

static int last(void) {
    int x;
    for (int i = 0; i < 3; i++) x = i;
    return x;
}

int main(void) {
    int v = 30;
    struct pair s = make(1, 2);
    int r = pick(1) + pick(0) + *choose(1, &v) + last();
    s = make(s.b, s.a);
    /* 8 + 30 + 2 + 2 = 42 */
    return r + (int)s.a;
}
