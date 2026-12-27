// softrast.c - spans, triangles, lines and a rotozoomer into a 32 bit
// frame buffer. Integer only, as it should be.
#include <stdint.h>

#define W 160
#define H 100

typedef uint32_t pixel;

static pixel fb[H][W];
static pixel tex[32][32];

#define RGB(r, g, b) ((pixel)(r) << 16 | (pixel)(g) << 8 | (pixel)(b))

static int imin(int a, int b) { return a < b ? a : b; }
static int imax(int a, int b) { return a > b ? a : b; }
static int iabs(int a) { return a < 0 ? -a : a; }

// quarter wave sine table by the usual parabola, 256 steps, 8.8 result
static int isin(int a)
{
    a &= 255;
    int neg = a & 128;
    a &= 127;
    int v = (a * (128 - a)) >> 4;       // 0..256
    return neg ? -v : v;
}
#define icos(a) isin((a) + 64)

static void put(int x, int y, pixel c)
{
    if ((unsigned)x < W && (unsigned)y < H) fb[y][x] = c;
}

// 0 <= a <= 256, both channels pairs at once
static pixel blend(pixel dst, pixel src, unsigned a)
{
    pixel rb = ((dst & 0xFF00FF) * (256 - a) + (src & 0xFF00FF) * a) >> 8 & 0xFF00FF;
    pixel g  = ((dst & 0x00FF00) * (256 - a) + (src & 0x00FF00) * a) >> 8 & 0x00FF00;
    return rb | g;
}

static void line(int x0, int y0, int x1, int y1, pixel c)
{
    int dx = iabs(x1 - x0), sx = x0 < x1 ? 1 : -1;
    int dy = -iabs(y1 - y0), sy = y0 < y1 ? 1 : -1;
    int err = dx + dy;
    for (;;) {
        put(x0, y0, c);
        if (x0 == x1 && y0 == y1) break;
        int e2 = 2 * err;
        if (e2 >= dy) { err += dy; x0 += sx; }
        if (e2 <= dx) { err += dx; y0 += sy; }
    }
}

typedef struct { int x, y; int r, g, b; } vertex;       // x, y in 28.4

static int edge(const vertex *a, const vertex *b, int px, int py)
{
    return (b->x - a->x) * (py - a->y) - (b->y - a->y) * (px - a->x);
}

static int topleft(const vertex *a, const vertex *b)
{
    return (a->y == b->y && b->x > a->x) || b->y < a->y;
}

// gouraud shaded, top left rule, so shared edges are drawn exactly once
static int triangle(vertex a, vertex b, vertex c, unsigned alpha)
{
    int area = edge(&a, &b, c.x, c.y), drawn = 0;
    if (area == 0) return 0;
    if (area < 0) { vertex t = b; b = c; c = t; area = -area; }

    int x0 = imax(imin(a.x, imin(b.x, c.x)) >> 4, 0);
    int y0 = imax(imin(a.y, imin(b.y, c.y)) >> 4, 0);
    int x1 = imin(imax(a.x, imax(b.x, c.x)) >> 4, W - 1);
    int y1 = imin(imax(a.y, imax(b.y, c.y)) >> 4, H - 1);
    int ba = topleft(&b, &c) ? 0 : -1;
    int bb = topleft(&c, &a) ? 0 : -1;
    int bc = topleft(&a, &b) ? 0 : -1;

    for (int y = y0; y <= y1; y++) {
        for (int x = x0; x <= x1; x++) {
            int px = x * 16 + 8, py = y * 16 + 8;
            int wa = edge(&b, &c, px, py);
            int wb = edge(&c, &a, px, py);
            int wc = edge(&a, &b, px, py);
            if (wa + ba < 0 || wb + bb < 0 || wc + bc < 0) continue;
            int64_t r = (int64_t)wa * a.r + (int64_t)wb * b.r + (int64_t)wc * c.r;
            int64_t g = (int64_t)wa * a.g + (int64_t)wb * b.g + (int64_t)wc * c.g;
            int64_t l = (int64_t)wa * a.b + (int64_t)wb * b.b + (int64_t)wc * c.b;
            pixel col = RGB(r / area, g / area, l / area);
            fb[y][x] = blend(fb[y][x], col, alpha);
            drawn++;
        }
    }
    return drawn;
}

static void make_texture(void)
{
    for (int y = 0; y < 32; y++)
        for (int x = 0; x < 32; x++) {
            int v = (x ^ y) * 8;
            tex[y][x] = RGB(v, 255 - v, (x * y) & 255);
        }
}

static void rotozoom(int frame)
{
    int s = isin(frame * 3), c = icos(frame * 3), zoom = 256 + isin(frame * 5) / 2;
    int dux = c * zoom >> 8, dvx = s * zoom >> 8;
    for (int y = 0; y < H; y++) {
        uint32_t u = (uint32_t)(-dvx * (y - H / 2) - dux * (W / 2));
        uint32_t v = (uint32_t)( dux * (y - H / 2) - dvx * (W / 2));
        for (int x = 0; x < W; x++) {
            fb[y][x] = tex[v >> 8 & 31][u >> 8 & 31];
            u += (uint32_t)dux;
            v += (uint32_t)dvx;
        }
    }
}

// plain 3x3 box blur, in place with two line buffers
static void blur(void)
{
    static pixel above[W], here[W];
    for (int x = 0; x < W; x++) above[x] = fb[0][x];
    for (int y = 1; y < H - 1; y++) {
        for (int x = 0; x < W; x++) here[x] = fb[y][x];
        for (int x = 1; x < W - 1; x++) {
            unsigned r = 0, g = 0, b = 0;
            for (int k = -1; k <= 1; k++) {
                pixel p[3] = { above[x + k], here[x + k], fb[y + 1][x + k] };
                for (int i = 0; i < 3; i++) {
                    r += p[i] >> 16;
                    g += p[i] >> 8 & 255;
                    b += p[i] & 255;
                }
            }
            fb[y][x] = RGB(r / 9, g / 9, b / 9);
        }
        for (int x = 0; x < W; x++) above[x] = here[x];
    }
}

static uint32_t crc_line(uint32_t c, const pixel *p)
{
    for (int i = 0; i < W; i++)
        for (int k = 0; k < 24; k += 8) {
            c ^= p[i] >> k & 255;
            for (int j = 0; j < 8; j++) c = c >> 1 ^ (c & 1 ? 0xEDB88320u : 0);
        }
    return c;
}

int main(void)
{
    uint32_t sum = 0;
    make_texture();
    for (int frame = 0; frame < 6; frame++) {
        rotozoom(frame * 9);

        // a quad from two triangles: the diagonal must have no gap and no overlap
        vertex q[4] = {
            { 20 * 16, 10 * 16, 255, 0, 0 },   { 120 * 16 + 5, 15 * 16, 0, 255, 0 },
            { 130 * 16, 90 * 16, 0, 0, 255 },  { 25 * 16, 80 * 16 + 9, 255, 255, 255 },
        };
        for (int i = 0; i < 4; i++) q[i].x += icos(frame * 10 + i * 64) / 2;
        int n = triangle(q[0], q[1], q[2], 160) + triangle(q[0], q[2], q[3], 160);
        int whole = 0;
        for (int y = 0; y < H; y++)
            for (int x = 0; x < W; x++) {
                int in = 0, px = x * 16 + 8, py = y * 16 + 8;
                for (int i = 0; i < 4; i++) in += edge(&q[i], &q[(i + 1) & 3], px, py) > 0;
                whole += in == 4;
            }
        if (n < whole || n > whole + 8) return 1;      // only border pixels may differ

        for (int i = 0; i < 16; i++)
            line(W / 2, H / 2, W / 2 + icos(i * 16 + frame) / 3, H / 2 + isin(i * 16 + frame) / 3,
                 RGB(255, i * 16, 0));
        blur();
        uint32_t c = 0xFFFFFFFFu;
        for (int y = 0; y < H; y++) c = crc_line(c, fb[y]);
        sum = sum * 33 + ~c;
    }
    return (int)((sum ^ sum >> 9 ^ sum >> 18) & 255);
}
