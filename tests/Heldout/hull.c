/* Computational geometry on integer points: convex hull by Andrew's monotone
 * chain, polygon area, point-in-polygon and segment intersection.  Checks
 * Pick's theorem on the hull by counting lattice points. */

#include <stdbool.h>
#include <stdint.h>

typedef struct { int x, y; } point;

#define NPTS 60

static int64_t cross(point o, point a, point b)
{
    return (int64_t)(a.x - o.x) * (b.y - o.y) - (int64_t)(a.y - o.y) * (b.x - o.x);
}

static int sign(int64_t v) { return (v > 0) - (v < 0); }

static bool before(point a, point b)
{
    return a.x < b.x || (a.x == b.x && a.y < b.y);
}

static void sort_points(point *p, int n)
{
    for (int gap = n / 2; gap > 0; gap /= 2)
        for (int i = gap; i < n; i++) {
            point t = p[i];
            int j = i;
            for (; j >= gap && before(t, p[j - gap]); j -= gap)
                p[j] = p[j - gap];
            p[j] = t;
        }
}

/* p is sorted in place; hull needs room for n + 1 points.  Counterclockwise,
 * without collinear points. */
static int convex_hull(point *p, int n, point *hull)
{
    int k = 0;

    sort_points(p, n);
    for (int i = 0; i < n; i++) {
        while (k >= 2 && cross(hull[k - 2], hull[k - 1], p[i]) <= 0)
            k--;
        hull[k++] = p[i];
    }
    for (int i = n - 2, lower = k + 1; i >= 0; i--) {
        while (k >= lower && cross(hull[k - 2], hull[k - 1], p[i]) <= 0)
            k--;
        hull[k++] = p[i];
    }
    return k > 1 ? k - 1 : k;
}

static int64_t twice_area(const point *poly, int n)
{
    int64_t s = 0;
    for (int i = 0, j = n - 1; i < n; j = i++)
        s += (int64_t)poly[j].x * poly[i].y - (int64_t)poly[i].x * poly[j].y;
    return s;
}

static bool on_segment(point a, point b, point p)
{
    return cross(a, b, p) == 0
        && (a.x < b.x ? a.x : b.x) <= p.x && p.x <= (a.x > b.x ? a.x : b.x)
        && (a.y < b.y ? a.y : b.y) <= p.y && p.y <= (a.y > b.y ? a.y : b.y);
}

static bool intersects(point a, point b, point c, point d)
{
    int d1 = sign(cross(a, b, c)), d2 = sign(cross(a, b, d));
    int d3 = sign(cross(c, d, a)), d4 = sign(cross(c, d, b));

    if (d1 * d2 < 0 && d3 * d4 < 0)
        return true;
    return on_segment(a, b, c) || on_segment(a, b, d)
        || on_segment(c, d, a) || on_segment(c, d, b);
}

/* 1 inside, 0 on the boundary, -1 outside; any simple polygon. */
static int locate(const point *poly, int n, point p)
{
    bool in = false;

    for (int i = 0, j = n - 1; i < n; j = i++) {
        point a = poly[i], b = poly[j];
        if (on_segment(a, b, p))
            return 0;
        if ((a.y > p.y) != (b.y > p.y)) {
            int64_t c = cross(a, b, p);
            if ((b.y > a.y) == (c > 0))
                in = !in;
        }
    }
    return in ? 1 : -1;
}

int main(void)
{
    static const point arrow[] = { { 0, 0 }, { 10, 5 }, { 0, 10 }, { 4, 5 } };
    point pts[NPTS], hull[NPTS + 1];
    unsigned r = 99;

    for (int i = 0; i < NPTS; i++) {
        r = r * 69069u + 1u;
        pts[i].x = (int)(r >> 24) % 61 - 30;
        r = r * 69069u + 1u;
        pts[i].y = (int)(r >> 24) % 41 - 20;
    }

    int n = convex_hull(pts, NPTS, hull);
    if (n < 3)
        return 1;
    for (int i = 0; i < n; i++)
        if (cross(hull[i], hull[(i + 1) % n], hull[(i + 2) % n]) <= 0)
            return 2;
    for (int i = 0; i < NPTS; i++)
        if (locate(hull, n, pts[i]) < 0)
            return 3;

    /* Pick: 2A = 2I + B - 2 */
    int inside = 0, boundary = 0;
    for (int y = -21; y <= 21; y++)
        for (int x = -31; x <= 31; x++) {
            int where = locate(hull, n, (point){ x, y });
            inside += where > 0;
            boundary += where == 0;
        }
    int64_t area2 = twice_area(hull, n);
    if (area2 != 2 * inside + boundary - 2)
        return 4;

    /* A concave polygon: the notch at (2,5) is outside. */
    if (locate(arrow, 4, (point){ 2, 5 }) != -1 || locate(arrow, 4, (point){ 6, 5 }) != 1
        || locate(arrow, 4, (point){ 4, 5 }) != 0 || twice_area(arrow, 4) != 60)
        return 5;

    if (!intersects((point){ 0, 0 }, (point){ 4, 4 }, (point){ 0, 4 }, (point){ 4, 0 })
        || intersects((point){ 0, 0 }, (point){ 1, 1 }, (point){ 2, 2 }, (point){ 3, 3 })
        || !intersects((point){ 0, 0 }, (point){ 4, 0 }, (point){ 2, 0 }, (point){ 2, 9 }))
        return 6;

    return (int)((area2 + 5 * n + boundary) % 119) + 7;
}
