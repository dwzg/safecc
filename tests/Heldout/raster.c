/*
 * Drawing into a 1-bit framebuffer of the kind used by small OLED displays:
 * each byte holds eight vertical pixels.  Lines, circles, rectangles,
 * clipped blits and a scanline flood fill with an explicit stack.
 */
#include <stdbool.h>
#include <stdint.h>

#define WIDTH  64
#define HEIGHT 48
#define PAGES  (HEIGHT / 8)

static uint8_t fb[PAGES][WIDTH];

static bool on_screen(int x, int y)
{
    return (unsigned)x < WIDTH && (unsigned)y < HEIGHT;
}

static void clear(void)
{
    for (int p = 0; p < PAGES; p++)
        for (int x = 0; x < WIDTH; x++)
            fb[p][x] = 0;
}

static void plot(int x, int y)
{
    if (on_screen(x, y))
        fb[y >> 3][x] |= (uint8_t)(1u << (y & 7));
}

static bool pixel(int x, int y)
{
    return on_screen(x, y) && (fb[y >> 3][x] >> (y & 7) & 1);
}

static int iabs(int v) { return v < 0 ? -v : v; }

static void line(int x0, int y0, int x1, int y1)
{
    int dx = iabs(x1 - x0), dy = -iabs(y1 - y0);
    int sx = x0 < x1 ? 1 : -1, sy = y0 < y1 ? 1 : -1;
    int err = dx + dy;

    for (;;) {
        plot(x0, y0);
        if (x0 == x1 && y0 == y1)
            break;
        int e2 = 2 * err;
        if (e2 >= dy) {
            err += dy;
            x0 += sx;
        }
        if (e2 <= dx) {
            err += dx;
            y0 += sy;
        }
    }
}

static void circle(int cx, int cy, int r)
{
    int x = r, y = 0, d = 1 - r;

    while (x >= y) {
        const int px[4] = { x, y, -y, -x }, py[4] = { y, x, x, y };
        for (int i = 0; i < 4; i++) {
            plot(cx + px[i], cy + py[i]);
            plot(cx + px[i], cy - py[i]);
        }
        y++;
        if (d < 0)
            d += 2 * y + 1;
        else
            d += 2 * (y - --x) + 1;
    }
}

static void rect(int x, int y, int w, int h)
{
    line(x, y, x + w - 1, y);
    line(x, y + h - 1, x + w - 1, y + h - 1);
    line(x, y, x, y + h - 1);
    line(x + w - 1, y, x + w - 1, y + h - 1);
}

/* Fill the 4-connected clear region around (x, y); returns pixels set,
 * or -1 if the span stack is too small. */
static int flood(int x, int y)
{
    struct { int8_t x, y; } stack[128];
    int sp = 0, filled = 0;

    stack[sp].x = (int8_t)x;
    stack[sp++].y = (int8_t)y;
    while (sp) {
        x = stack[--sp].x;
        y = stack[sp].y;
        if (!on_screen(x, y) || pixel(x, y))
            continue;
        while (x > 0 && !pixel(x - 1, y))
            x--;
        bool above = false, below = false;
        for (; x < WIDTH && !pixel(x, y); x++) {
            plot(x, y);
            filled++;
            for (int dy = -1; dy <= 1; dy += 2) {
                bool *open = dy < 0 ? &above : &below;
                bool clear_there = on_screen(x, y + dy) && !pixel(x, y + dy);
                if (clear_there && !*open) {
                    if (sp == 128)
                        return -1;
                    stack[sp].x = (int8_t)x;
                    stack[sp++].y = (int8_t)(y + dy);
                }
                *open = clear_there;
            }
        }
    }
    return filled;
}

static void blit(const uint8_t *glyph, int w, int x, int y)
{
    for (int col = 0; col < w; col++)
        for (int row = 0; row < 8; row++)
            if (glyph[col] >> row & 1)
                plot(x + col, y + row);
}

static int count(void)
{
    int n = 0;
    for (int p = 0; p < PAGES; p++)
        for (int x = 0; x < WIDTH; x++)
            for (unsigned b = fb[p][x]; b; b &= b - 1)
                n++;
    return n;
}

int main(void)
{
    static const uint8_t letter_A[5] = { 0x7E, 0x09, 0x09, 0x09, 0x7E };
    int total;

    line(0, 0, 63, 47);
    if (count() != 64 || !pixel(0, 0) || !pixel(63, 47))
        return 1;
    clear();
    line(5, 40, 5, -10);                /* clipped at the top */
    if (count() != 41)
        return 2;

    clear();
    rect(10, 10, 20, 12);
    if (count() != 2 * 20 + 2 * 10)
        return 3;
    if (flood(15, 15) != 18 * 10 || count() != 20 * 12)
        return 4;

    clear();
    circle(32, 24, 15);
    for (int y = 0; y < HEIGHT; y++)    /* four-fold symmetry */
        for (int x = 1; x < WIDTH; x++)
            if (pixel(x, y) != pixel(64 - x, y) || (y && pixel(x, y) != pixel(x, 48 - y)))
                return 5;
    int rim = count();
    int inside = flood(32, 24);
    if (inside < 600 || inside > 707 || pixel(0, 0))
        return 6;
    int outside = flood(0, 0);
    if (rim + inside + outside != WIDTH * HEIGHT)
        return 7;

    clear();
    blit(letter_A, 5, 3, 5);            /* straddles two pages */
    blit(letter_A, 5, -2, 44);          /* clipped on two sides */
    total = count();
    if (!pixel(3, 6) || pixel(3, 5) || !pixel(7, 11))
        return 8;

    return (rim + 3 * inside + total) % 117 + 9;
}
