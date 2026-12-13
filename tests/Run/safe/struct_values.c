/* Structures as values: assigned as a whole (C17 6.5.16.1p1, p2), passed
   to a function (6.5.2.2p4: the parameter is an object of its own),
   returned (6.8.6.4p3), and a member of the value of a call
   (6.5.2.3p3). */
struct P { int x; int y; };
struct Q { struct P a; long b[2]; char c; };

static struct P mk(int x, int y) { struct P p = { x, y }; return p; }
static int sum(struct P p) { p.x += 1; return p.x + p.y; }
static struct P swap(struct P p) { struct P r; r.x = p.y; r.y = p.x; return r; }
static void set(struct Q *q, struct P p) { q->a = p; q->b[0] = p.x; }
static struct P get(const struct Q *q) { return q->a; }

static struct Q g;
static struct P tab[3];
static const struct P origin = { 3, 4 };

int main(void) {
    struct P a = mk(1, 2);
    struct P b = a;
    struct P c;
    c = b;
    g.a = c;
    struct Q q = g;
    q.b[1] = 4;
    g = q;
    set(&g, swap(a));
    tab[1] = get(&g);
    tab[2] = tab[1];
    struct P d;
    d = c = tab[2];
    int i = 2;
    tab[i - 2] = i ? d : origin;
    /* sum(a) is 4: the function changes its own object, not `a` */
    return sum(a) + sum(a) + sum(g.a) + (int)g.b[1] + sum(tab[0]) * 10
        + sum(swap(mk(3, 4))) + mk(5, 6).y + (int)g.b[0];
}
