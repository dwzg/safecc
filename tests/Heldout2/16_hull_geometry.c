/* 2-D computational geometry on integer coordinates: convex hull (monotone
 * chain), area, diameter and width by rotating calipers, point location. */

#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

typedef struct { int32_t x, y; } Point;

typedef struct {
    Point *v;
    int n;
} Polygon;

static int64_t cross(Point o, Point a, Point b)
{
    return (int64_t)(a.x - o.x) * (b.y - o.y) - (int64_t)(a.y - o.y) * (b.x - o.x);
}

static int64_t dist2(Point a, Point b)
{
    int64_t dx = a.x - b.x, dy = a.y - b.y;
    return dx * dx + dy * dy;
}

static int cmp_point(const Point *a, const Point *b)
{
    if (a->x != b->x)
        return a->x < b->x ? -1 : 1;
    return (a->y > b->y) - (a->y < b->y);
}

/* Shell sort with Ciura's gaps; plenty for these sizes. */
static void sort_points(Point *p, int n)
{
    static const int gaps[] = { 701, 301, 132, 57, 23, 10, 4, 1 };

    for (size_t g = 0; g < sizeof gaps / sizeof gaps[0]; g++) {
        int gap = gaps[g];
        for (int i = gap; i < n; i++) {
            Point t = p[i];
            int j = i;
            for (; j >= gap && cmp_point(&t, &p[j - gap]) < 0; j -= gap)
                p[j] = p[j - gap];
            p[j] = t;
        }
    }
}

/* Counter-clockwise, without collinear points.  Sorts `p` in place; `out`
 * must have room for n + 1 points. */
static Polygon convex_hull(Point *p, int n, Point *out)
{
    Polygon h = { out, 0 };
    int i, lower;

    sort_points(p, n);
    for (i = 0; i < n; i++) {
        if (i > 0 && cmp_point(&p[i], &p[i - 1]) == 0)
            continue;
        while (h.n >= 2 && cross(out[h.n - 2], out[h.n - 1], p[i]) <= 0)
            h.n--;
        out[h.n++] = p[i];
    }
    lower = h.n + 1;
    for (i = n - 2; i >= 0; i--) {
        if (cmp_point(&p[i], &p[i + 1]) == 0)
            continue;
        while (h.n >= lower && cross(out[h.n - 2], out[h.n - 1], p[i]) <= 0)
            h.n--;
        out[h.n++] = p[i];
    }
    if (h.n > 1)
        h.n--;                  /* the first point was added again */
    return h;
}

static int64_t area2(Polygon g)
{
    int64_t a = 0;

    for (int i = 0, j = g.n - 1; i < g.n; j = i++)
        a += (int64_t)g.v[j].x * g.v[i].y - (int64_t)g.v[i].x * g.v[j].y;
    return a;
}

static int64_t diameter2(Polygon h)
{
    int64_t best = 0;
    int j = 1;

    if (h.n < 2)
        return 0;
    for (int i = 0; i < h.n; i++) {
        Point a = h.v[i], b = h.v[(i + 1) % h.n];
        while (cross(a, b, h.v[(j + 1) % h.n]) > cross(a, b, h.v[j]))
            j = (j + 1) % h.n;
        int64_t d = dist2(a, h.v[j]), e = dist2(b, h.v[j]);
        if (d > best) best = d;
        if (e > best) best = e;
    }
    return best;
}

typedef enum { OUTSIDE, ON_EDGE, INSIDE } Location;

/* Works for any simple polygon. */
static Location locate(Polygon g, Point q)
{
    bool in = false;

    for (int i = 0, j = g.n - 1; i < g.n; j = i++) {
        Point a = g.v[j], b = g.v[i];
        int64_t c = cross(a, b, q);
        if (c == 0 && (q.x < a.x) != (q.x <= b.x - (a.x == b.x)) && a.x != b.x)
            return ON_EDGE;
        if (c == 0 && q.x >= (a.x < b.x ? a.x : b.x) && q.x <= (a.x > b.x ? a.x : b.x)
                   && q.y >= (a.y < b.y ? a.y : b.y) && q.y <= (a.y > b.y ? a.y : b.y))
            return ON_EDGE;
        if ((a.y > q.y) != (b.y > q.y) && (c > 0) == (b.y > a.y))
            in = !in;
    }
    return in ? INSIDE : OUTSIDE;
}

/* O(log n) for convex polygons in counter-clockwise order. */
static Location locate_convex(Polygon h, Point q)
{
    int lo = 1, hi = h.n - 1;
    int64_t c, first, last;

    if (h.n < 3)
        return locate(h, q);
    first = cross(h.v[0], h.v[1], q);
    last = cross(h.v[0], h.v[h.n - 1], q);
    if (first < 0 || last > 0)
        return OUTSIDE;
    while (hi - lo > 1) {
        int mid = (lo + hi) / 2;
        if (cross(h.v[0], h.v[mid], q) >= 0)
            lo = mid;
        else
            hi = mid;
    }
    c = cross(h.v[lo], h.v[hi], q);
    if (c < 0)
        return OUTSIDE;
    if (c == 0 || (first == 0 && lo == 1) || (last == 0 && hi == h.n - 1))
        return dist2(h.v[0], q) <= diameter2(h) ? ON_EDGE : OUTSIDE;
    return INSIDE;
}

/* Integer square root, rounded down. */
static uint32_t isqrt64(uint64_t v)
{
    uint64_t r = 0, bit = (uint64_t)1 << 62;

    while (bit > v)
        bit >>= 2;
    for (; bit; bit >>= 2) {
        if (v >= r + bit) {
            v -= r + bit;
            r = (r >> 1) + bit;
        } else {
            r >>= 1;
        }
    }
    return (uint32_t)r;
}

static uint32_t seed = 20240229u;

static int32_t rnd(int32_t span)
{
    seed = seed * 214013u + 2531011u;
    return (int32_t)((seed >> 12) % (uint32_t)(2 * span + 1)) - span;
}

static uint32_t mix(uint32_t h, uint64_t v)
{
    h = (h ^ (uint32_t)v) * 16777619u;
    return (h ^ (uint32_t)(v >> 32)) * 16777619u;
}

#define N 600

int main(void)
{
    static Point cloud[N], hull_pts[N + 1];
    static const Point arrow[] = {
        { 0, 0 }, { 40, 0 }, { 40, -20 }, { 80, 20 }, { 40, 60 }, { 40, 40 }, { 0, 40 }, { 15, 20 }
    };
    static const struct { Point q; Location where; } probes[] = {
        { { 5, 20 }, OUTSIDE }, { { 15, 20 }, ON_EDGE }, { { 20, 20 }, INSIDE },
        { { 79, 20 }, INSIDE }, { { 60, 0 }, ON_EDGE },  { { 61, 0 }, OUTSIDE },
        { { 40, -10 }, ON_EDGE }, { { 39, -10 }, OUTSIDE }, { { -3, 0 }, OUTSIDE },
        { { 0, 40 }, ON_EDGE },
    };
    Point outline[8];
    uint32_t h = 2166136261u;
    int round, i, j;

    for (i = 0; i < 8; i++)
        outline[i] = arrow[i];
    Polygon shape = { outline, 8 };
    for (i = 0; i < (int)(sizeof probes / sizeof probes[0]); i++)
        if (locate(shape, probes[i].q) != probes[i].where)
            return 1 + i;
    if (area2(shape) != 2 * (40 * 40 + 40 * 40 - 20 * 15 ))
        return 20;

    for (round = 0; round < 4; round++) {
        int32_t span = round == 0 ? 20 : 30000 * round;
        int64_t brute = 0;
        int counts[3] = { 0, 0, 0 };

        for (i = 0; i < N; i++) {
            Point p;
            do {
                p.x = rnd(span);
                p.y = rnd(span);
            } while (round == 2 && dist2(p, (Point){ 0, 0 }) > (int64_t)span * span);
            cloud[i] = p;
        }
        Polygon hull = convex_hull(cloud, N, hull_pts);
        for (i = 0; i < hull.n; i++) {
            if (cross(hull.v[i], hull.v[(i + 1) % hull.n], hull.v[(i + 2) % hull.n]) <= 0)
                return 21;
            for (j = 0; j < i; j++)
                if (dist2(hull.v[i], hull.v[j]) > brute)
                    brute = dist2(hull.v[i], hull.v[j]);
            h = mix(h, (uint32_t)hull.v[i].x * 65599u + (uint32_t)hull.v[i].y);
        }
        if (diameter2(hull) != brute)
            return 22;
        for (i = 0; i < N; i++)
            if (locate_convex(hull, cloud[i]) == OUTSIDE)
                return 23;
        for (i = 0; i < 300; i++) {
            Point q;
            q.x = rnd(span + span / 4);
            q.y = rnd(span + span / 4);
            Location a = locate(hull, q), b = locate_convex(hull, q);
            if (a != b)
                return 24;
            counts[a]++;
        }
        h = mix(h, (uint64_t)area2(hull));
        h = mix(h, isqrt64((uint64_t)brute));
        h = mix(h, (uint64_t)counts[0] << 40 | (uint64_t)counts[1] << 20 | (uint64_t)counts[2]);
        h = mix(h, (uint64_t)hull.n);
    }
    return 30 + (int)((h ^ h >> 13) % 220u);
}
