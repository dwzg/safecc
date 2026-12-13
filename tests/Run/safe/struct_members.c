/* A structure that is assigned member by member has a value once every
   member is assigned (C17 6.3.2.1p2), on every path; one inside another is
   assigned as a whole (6.5.16.1p2), which assigns its members. */
struct V { short a; int b; };
struct W { struct V v[2]; struct V last; unsigned n; };

static struct V pick(int k) {
    struct V r;
    if (k > 0) { r.a = 1; r.b = k; }
    else { r.b = -k; r.a = 2; }
    return r;
}

static unsigned total(struct W w) {
    return (unsigned)(w.v[0].a + w.v[0].b + w.v[1].a + w.v[1].b + w.last.a + w.last.b) + w.n;
}

int main(void) {
    struct W w;
    w.v[0] = pick(5);
    w.v[1] = pick(-7);
    w.last = w.v[1];
    w.n = 100;
    struct W u = w;
    u.last.b = 30;
    return (int)(total(w) + total(u));
}
