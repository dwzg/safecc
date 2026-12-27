// Shapes in a tagged union: designated initialisers, compound literals,
// _Generic, _Static_assert, anonymous members, no old habits.
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct point { int32_t x, y; } point;

typedef struct shape {
    enum shape_kind { SHAPE_CIRCLE, SHAPE_RECT, SHAPE_POLY } kind;
    point at;
    union {
        struct { int32_t radius; };
        struct { int32_t width, height; };
        struct { size_t len; const point *pts; } poly;
    };
} shape;

typedef struct box { alignas(16) point min; point max; } box;

_Static_assert(alignof(box) == 16, "boxes go through SIMD code elsewhere");
_Static_assert((int)SHAPE_CIRCLE == 0, "a zeroed shape is a circle of radius 0");

static inline int32_t max_i32(int32_t a, int32_t b) { return a > b ? a : b; }
static inline int64_t max_i64(int64_t a, int64_t b) { return a > b ? a : b; }
static inline double  max_f64(double a, double b)   { return a > b ? a : b; }

#define max(a, b) _Generic((a) + (b), \
    int32_t: max_i32,                 \
    int64_t: max_i64,                 \
    double:  max_f64)((a), (b))

#define translate(s, ...) shape_translate((s), (point){ __VA_ARGS__ })

static shape shape_translate(shape s, point by)
{
    s.at = (point){ .x = s.at.x + by.x, .y = s.at.y + by.y };
    return s;
}

static box shape_bounds(const shape s[static 1])
{
    box b = { .min = s->at, .max = s->at };
    switch (s->kind) {
    case SHAPE_CIRCLE:
        b.min.x -= s->radius; b.min.y -= s->radius;
        b.max.x += s->radius; b.max.y += s->radius;
        break;
    case SHAPE_RECT:
        b.max.x += s->width; b.max.y += s->height;
        break;
    case SHAPE_POLY:
        for (size_t i = 0; i < s->poly.len; ++i) {
            b.max.x = max(b.max.x, s->at.x + s->poly.pts[i].x);
            b.max.y = max(b.max.y, s->at.y + s->poly.pts[i].y);
        }
        break;
    }
    return b;
}

static int64_t shape_area2(const shape s[static 1])     // twice the area
{
    int64_t sum = 0;
    switch (s->kind) {
    case SHAPE_CIRCLE: return (int64_t)s->radius * s->radius * 710 / 113;
    case SHAPE_RECT:   return INT64_C(2) * s->width * s->height;
    case SHAPE_POLY:
        for (size_t i = 0, j = s->poly.len - 1; i < s->poly.len; j = i++)
            sum += (int64_t)s->poly.pts[j].x * s->poly.pts[i].y
                 - (int64_t)s->poly.pts[i].x * s->poly.pts[j].y;
        return max(sum, -sum);
    }
    return 0;
}

int main(void)
{
    const shape shapes[] = {
        { .kind = SHAPE_CIRCLE, .at = { 10, 20 }, .radius = 7 },
        [2] = { .kind = SHAPE_POLY, .poly = { 4, (const point[]){ { 0, 0 }, { 8, 1 }, { 9, 9 }, { 2, 6 } } } },
        [1] = { SHAPE_RECT, { .y = 5 }, .width = 30, .height = 4 },
    };
    int64_t area = 0, biggest = 0;
    int32_t reach = 0;

    for (size_t i = 0; i < sizeof shapes / sizeof *shapes; ++i) {
        const shape moved = translate(shapes[i], .x = 3, .y = -(int32_t)i);
        const box b = shape_bounds(&moved);
        reach = max(reach, b.max.x * 2 - b.min.y);
        biggest = max(biggest, shape_area2(&moved));
        area += shape_area2(&moved);
    }
    const bool consistent = max(0.5, (double)biggest) == (double)biggest && biggest <= area;
    return consistent ? (int)((area + reach) % 200) + 20 : 1;
}
