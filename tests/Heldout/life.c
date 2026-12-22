// Conway's Game of Life on a 64x32 torus.  Each row is one 64-bit word and
// neighbour counts are computed for 64 cells at once with bitwise adders.
// A plain cell-by-cell version cross-checks every generation.

#include <stdbool.h>
#include <stdint.h>

#define ROWS 32

typedef struct {
    uint64_t row[ROWS];
} Board;

static inline uint64_t rotl(uint64_t x) { return x << 1 | x >> 63; }
static inline uint64_t rotr(uint64_t x) { return x >> 1 | x << 63; }

// Bit-sliced counter: s0 + 2*s1 + 4*s2, saturating information above 4.
static void add_plane(uint64_t *s0, uint64_t *s1, uint64_t *s2, uint64_t v)
{
    uint64_t c0 = *s0 & v;
    *s0 ^= v;
    uint64_t c1 = *s1 & c0;
    *s1 ^= c0;
    *s2 |= c1;
}

static Board step(const Board *b)
{
    Board next;

    for (int y = 0; y < ROWS; y++) {
        const uint64_t up   = b->row[(y + ROWS - 1) % ROWS];
        const uint64_t mid  = b->row[y];
        const uint64_t down = b->row[(y + 1) % ROWS];
        const uint64_t planes[8] = {
            rotl(up),   up,   rotr(up),
            rotl(mid),        rotr(mid),
            rotl(down), down, rotr(down),
        };
        uint64_t s0 = 0, s1 = 0, s2 = 0;
        for (int i = 0; i < 8; i++)
            add_plane(&s0, &s1, &s2, planes[i]);
        next.row[y] = s1 & ~s2 & (s0 | mid);
    }
    return next;
}

static bool alive(const Board *b, int x, int y)
{
    return b->row[(y + ROWS) % ROWS] >> ((x + 64) % 64) & 1;
}

static Board step_slowly(const Board *b)
{
    Board next = { { 0 } };

    for (int y = 0; y < ROWS; y++) {
        for (int x = 0; x < 64; x++) {
            int n = 0;
            for (int dy = -1; dy <= 1; dy++)
                for (int dx = -1; dx <= 1; dx++)
                    if (dx || dy)
                        n += alive(b, x + dx, y + dy);
            if (n == 3 || (n == 2 && alive(b, x, y)))
                next.row[y] |= UINT64_C(1) << x;
        }
    }
    return next;
}

static bool equal(const Board *a, const Board *b)
{
    for (int y = 0; y < ROWS; y++)
        if (a->row[y] != b->row[y])
            return false;
    return true;
}

static int population(const Board *b)
{
    int n = 0;
    for (int y = 0; y < ROWS; y++)
        for (uint64_t r = b->row[y]; r; r &= r - 1)
            n++;
    return n;
}

static void stamp(Board *b, int x, int y, const char *pattern)
{
    for (int col = x; *pattern; pattern++) {
        if (*pattern == '/') {
            y++;
            col = x;
        } else {
            if (*pattern == '#')
                b->row[y % ROWS] |= UINT64_C(1) << (col % 64);
            col++;
        }
    }
}

// Runs n generations checking both versions; returns false on a mismatch.
static bool run(Board *b, int n)
{
    while (n--) {
        Board fast = step(b), slow = step_slowly(b);
        if (!equal(&fast, &slow))
            return false;
        *b = fast;
    }
    return true;
}

int main(void)
{
    Board b = { { 0 } };

    // A glider returns to its place after crossing the 64-wide torus.
    stamp(&b, 60, 29, ".#./..#/###");
    const Board start = b;
    if (!run(&b, 4) || population(&b) != 5 || equal(&b, &start))
        return 1;
    if (!run(&b, 252) || !equal(&b, &start))
        return 2;

    // Period two and still life.
    b = (Board){ { 0 } };
    stamp(&b, 10, 10, "###");
    stamp(&b, 30, 10, "##/##");
    const Board osc = b;
    if (!run(&b, 1) || equal(&b, &osc) || !run(&b, 1) || !equal(&b, &osc))
        return 3;

    // R-pentomino on the torus: long-lived and chaotic.
    b = (Board){ { 0 } };
    stamp(&b, 32, 16, ".##/##./.#.");
    int history = 0;
    for (int i = 0; i < 10; i++) {
        if (!run(&b, 20))
            return 4;
        history = (history * 7 + population(&b)) % 10007;
    }
    return history % 121 + 5;
}
