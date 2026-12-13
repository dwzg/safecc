/* Structures (C17 6.7.2.1, 6.5.2.3): members that are integers, arrays
   and structures, of static and of automatic storage duration. */
struct point { int x; int y; };
struct rec { struct point at; char tag; short n; int v[3]; };

static struct point origin = {3, 4};
static struct rec recs[2] = {{{1, 2}, 'a', 3, {4, 5, 6}}, {{7, 8}, 'b', 9, {10, 11, 12}}};
static const struct rec fixed = {{1, 1}, 'c', 2, {3, 5, 8}};
static struct { unsigned lo : 4; unsigned hi : 4; int rest; } bits;

static int norm1(int x, int y) { return (x < 0 ? -x : x) + (y < 0 ? -y : y); }

static int sum(int i) {
    int s = recs[i].at.x + recs[i].at.y + recs[i].n;
    for (int j = 0; j < 3; j++) s += recs[i].v[j];
    return s;
}

int main(void) {
    struct point p;
    p.x = origin.y;
    p.y = -origin.x;
    struct rec r = {{p.x, p.y}, 'z', 1, {0}};
    r.v[1] = norm1(r.at.x, r.at.y);
    int i = 1;
    recs[i].v[i + 1] -= fixed.v[2];
    recs[0].at.x += r.v[1];
    struct point ps[3];
    ps[0].x = 1; ps[0].y = 2; ps[1].x = 3; ps[1].y = 4; ps[2].x = 5; ps[2].y = 6;
    ps[i].y *= 2;
    bits.hi = 9;
    bits.lo = bits.hi + 9;
    bits.rest = bits.lo;
    /* 28 + 49 + 7 + 8 + ('z' - 'a') + 2 + 24 - 64 = 79 */
    return sum(0) + sum(1) + r.v[1] + ps[1].y + (r.tag - recs[0].tag) + bits.rest
        + (int)sizeof(struct rec) - 64;
}
