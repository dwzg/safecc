/*
 * canvas.c -- drawing on a 1 bit per pixel frame buffer, as for a small
 * monochrome display: lines, circles, polygons, flood fill, blits with raster
 * operations and a run-length coded export.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct Canvas {
  int width, height, stride;    /* stride in bytes; the leftmost pixel is the MSB */
  struct { int x0, y0, x1, y1; } clip;          /* half open */
  uint8_t *bits;
} Canvas;

typedef enum RasterOp { ROP_COPY, ROP_OR, ROP_XOR, ROP_ANDNOT } RasterOp;
typedef struct Pt { int16_t x, y; } Pt;

#define CANVAS_STRIDE(w) (((w) + 7) / 8)
#define DEFINE_CANVAS(name, w, h)                                       \
  static uint8_t name##_bits[CANVAS_STRIDE(w) * (h)];                   \
  static Canvas name = { (w), (h), CANVAS_STRIDE(w), { 0, 0, (w), (h) }, name##_bits }

static int imin(int a, int b) { return a < b ? a : b; }
static int imax(int a, int b) { return a > b ? a : b; }
static int iabs(int a) { return a < 0 ? -a : a; }

static void clear(Canvas *c)
{
  int i;
  for (i = 0; i < c->stride * c->height; i++)
    c->bits[i] = 0;
}

static bool get_pixel(const Canvas *c, int x, int y)
{
  if (x < 0 || y < 0 || x >= c->width || y >= c->height)
    return false;
  return c->bits[y * c->stride + (x >> 3)] >> (7 - (x & 7)) & 1;
}

static void apply(uint8_t *dst, uint8_t src, uint8_t mask, RasterOp op)
{
  switch (op) {
  case ROP_COPY:   *dst = (uint8_t)((*dst & ~mask) | (src & mask)); break;
  case ROP_OR:     *dst |= src & mask; break;
  case ROP_XOR:    *dst ^= src & mask; break;
  case ROP_ANDNOT: *dst &= (uint8_t)~(src & mask); break;
  }
}

static void plot(Canvas *c, int x, int y, RasterOp op)
{
  if (x < c->clip.x0 || y < c->clip.y0 || x >= c->clip.x1 || y >= c->clip.y1)
    return;
  apply(&c->bits[y * c->stride + (x >> 3)], 0xFF, (uint8_t)(0x80 >> (x & 7)), op);
}

/* Horizontal span [x0, x1), a byte at a time in the middle. */
static void hspan(Canvas *c, int x0, int x1, int y, RasterOp op)
{
  uint8_t *p, first, last;
  int n;

  if (y < c->clip.y0 || y >= c->clip.y1)
    return;
  x0 = imax(x0, c->clip.x0);
  x1 = imin(x1, c->clip.x1);
  if (x0 >= x1)
    return;
  p = &c->bits[y * c->stride + (x0 >> 3)];
  first = (uint8_t)(0xFF >> (x0 & 7));
  last = (uint8_t)(0xFF << (7 - ((x1 - 1) & 7)));
  n = ((x1 - 1) >> 3) - (x0 >> 3);
  if (n == 0) {
    apply(p, 0xFF, first & last, op);
    return;
  }
  apply(p++, 0xFF, first, op);
  while (--n > 0)
    apply(p++, 0xFF, 0xFF, op);
  apply(p, 0xFF, last, op);
}

/* Bresenham, all octants, both ends included */
static void line(Canvas *c, int x0, int y0, int x1, int y1, RasterOp op)
{
  int dx = iabs(x1 - x0), dy = -iabs(y1 - y0);
  int sx = x0 < x1 ? 1 : -1, sy = y0 < y1 ? 1 : -1;
  int err = dx + dy;

  for (;;) {
    int e2 = 2 * err;
    plot(c, x0, y0, op);
    if (x0 == x1 && y0 == y1)
      break;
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

static void disc(Canvas *c, int cx, int cy, int r, bool filled)
{
  int x = r, y = 0, err = 1 - r;

  while (x >= y) {
    if (filled) {
      hspan(c, cx - x, cx + x + 1, cy + y, ROP_OR);
      hspan(c, cx - x, cx + x + 1, cy - y, ROP_OR);
      hspan(c, cx - y, cx + y + 1, cy + x, ROP_OR);
      hspan(c, cx - y, cx + y + 1, cy - x, ROP_OR);
    } else {
      const int px[4] = { x, y, -x, -y }, py[4] = { y, x, y, x };
      int i;
      for (i = 0; i < 4; i++) {
        plot(c, cx + px[i], cy + py[i], ROP_OR);
        plot(c, cx + px[i], cy - py[i], ROP_OR);
      }
    }
    y++;
    if (err < 0) {
      err += 2 * y + 1;
    } else {
      x--;
      err += 2 * (y - x) + 1;
    }
  }
}

/* Even-odd scan conversion; pixel centres decide. */
static void fill_polygon(Canvas *c, const Pt *v, int n, RasterOp op)
{
  int y, i, j;

  for (y = c->clip.y0; y < c->clip.y1; y++) {
    int cross[16], k = 0;

    for (i = 0, j = n - 1; i < n; j = i++) {
      const Pt a = v[i], b = v[j];
      if ((a.y <= y) == (b.y <= y) || k == 16)
        continue;
      /* x of the edge at y + 1/2, rounded up */
      {
        int num = (2 * (y - a.y) + 1) * (b.x - a.x), den = 2 * (b.y - a.y), q;
        if (den < 0) {
          num = -num;
          den = -den;
        }
        q = num >= 0 ? (num + den - 1) / den : -(-num / den);
        cross[k++] = a.x + q;
      }
    }
    for (i = 1; i < k; i++) {           /* few crossings: insertion sort */
      int t = cross[i];
      for (j = i; j > 0 && cross[j - 1] > t; j--)
        cross[j] = cross[j - 1];
      cross[j] = t;
    }
    for (i = 0; i + 1 < k; i += 2)
      hspan(c, cross[i], cross[i + 1], y, op);
  }
}

/* Scanline flood fill of the unset region; returns pixels set, -1 if the
 * stack was too small. */
static int flood(Canvas *c, int x, int y)
{
  static Pt stack[256];
  int top = 0, count = 0;

  stack[top++] = (Pt){ (int16_t)x, (int16_t)y };
  while (top > 0) {
    int x0, x1, row;
    Pt p = stack[--top];
    if (get_pixel(c, p.x, p.y))
      continue;
    for (x0 = p.x; x0 > 0 && !get_pixel(c, x0 - 1, p.y); x0--)
      ;
    for (x1 = p.x + 1; x1 < c->width && !get_pixel(c, x1, p.y); x1++)
      ;
    hspan(c, x0, x1, p.y, ROP_OR);
    count += x1 - x0;
    for (row = p.y - 1; row <= p.y + 1; row += 2) {
      bool inside = false;
      if (row < 0 || row >= c->height)
        continue;
      for (x = x0; x < x1; x++) {
        bool open = !get_pixel(c, x, row);
        if (open && !inside) {
          if (top == 256)
            return -1;
          stack[top++] = (Pt){ (int16_t)x, (int16_t)row };
        }
        inside = open;
      }
    }
  }
  return count;
}

static void blit(Canvas *dst, int dx, int dy, const Canvas *src, RasterOp op)
{
  int x, y;

  for (y = imax(0, dst->clip.y0 - dy); y < imin(src->height, dst->clip.y1 - dy); y++) {
    uint8_t *row = dst->bits + (y + dy) * dst->stride;
    for (x = imax(0, dst->clip.x0 - dx); x < imin(src->width, dst->clip.x1 - dx); x++) {
      uint8_t bit = (uint8_t)(0x80 >> ((x + dx) & 7));
      apply(&row[(x + dx) >> 3], get_pixel(src, x, y) ? 0xFF : 0, bit, op);
    }
  }
}

/* Alternating run lengths, starting with white, as base-128 numbers. */
static size_t export_runs(const Canvas *c, uint8_t *out, size_t cap)
{
  const int total = c->width * c->height;
  size_t n = 0;
  bool colour = false;
  int i = 0;

  while (i < total) {
    unsigned run = 0;
    while (i < total && get_pixel(c, i % c->width, i / c->width) == colour) {
      run++;
      i++;
    }
    for (; run >= 128; run >>= 7)
      if (n < cap)
        out[n++] = (uint8_t)(run | 128);
    if (n < cap)
      out[n++] = (uint8_t)run;
    colour = !colour;
  }
  return n;
}

static bool import_runs(Canvas *c, const uint8_t *in, size_t n)
{
  const int total = c->width * c->height;
  bool colour = false;
  int i = 0;

  clear(c);
  while (n > 0) {
    int run = 0, shift = 0;
    do {
      if (n == 0)
        return false;
      run |= (*in & 127) << shift;
      shift += 7;
      n--;
    } while (*in++ & 128);
    if (run > total - i)
      return false;
    for (; run > 0; run--, i++)
      if (colour)
        plot(c, i % c->width, i / c->width, ROP_OR);
    colour = !colour;
  }
  return i == total;
}

static int count_pixels(const Canvas *c)
{
  int x, y, n = 0;
  for (y = 0; y < c->height; y++)
    for (x = 0; x < c->width; x++)
      n += get_pixel(c, x, y);
  return n;
}

DEFINE_CANVAS(screen, 125, 64);
DEFINE_CANVAS(copy, 125, 64);
DEFINE_CANVAS(sprite, 17, 11);

int main(void)
{
  static const Pt star[] = { { 60, 2 }, { 72, 38 }, { 42, 16 }, { 78, 16 }, { 48, 38 } };
  static uint8_t packed[2000];
  uint32_t h = 2166136261u;
  size_t n, i;
  int k, pixels, filled;

  disc(&sprite, 8, 5, 5, true);
  if (count_pixels(&sprite) != 97)
    return 1;
  line(&sprite, 0, 0, 16, 10, ROP_XOR);

  /* a line drawn in either direction covers the same number of pixels */
  line(&screen, 3, 60, 120, 47, ROP_OR);
  if (count_pixels(&screen) != 118)
    return 2;
  line(&screen, 3, 60, 120, 47, ROP_XOR);
  if (count_pixels(&screen) != 0)
    return 3;

  for (k = 0; k < 16; k++)
    line(&screen, 100, 32, 100 + 5 * (k % 8 - 4), k < 8 ? 10 : 70, ROP_OR);   /* clipped */
  fill_polygon(&screen, star, 5, ROP_XOR);
  disc(&screen, 25, 32, 20, false);
  pixels = count_pixels(&screen);
  filled = flood(&screen, 25, 32);
  if (filled < 1100 || filled > 1256 || count_pixels(&screen) != pixels + filled)
    return 4;

  blit(&screen, -5, -3, &sprite, ROP_OR);
  blit(&screen, 116, 58, &sprite, ROP_COPY);
  blit(&screen, 21, 27, &sprite, ROP_ANDNOT);
  screen.clip.x0 = 30;
  screen.clip.x1 = 91;
  hspan(&screen, -10, 300, 50, ROP_XOR);
  blit(&screen, 24, 52, &sprite, ROP_XOR);

  n = export_runs(&screen, packed, sizeof packed);
  if (n == sizeof packed || !import_runs(&copy, packed, n) || import_runs(&sprite, packed, n))
    return 5;
  blit(&copy, 0, 0, &screen, ROP_XOR);
  if (count_pixels(&copy) != 0)
    return 6;
  for (i = 0; i < n; i++)
    h = (h ^ packed[i]) * 16777619u;
  h = (h ^ (uint32_t)filled) * 16777619u;
  return 7 + (int)((h ^ h >> 16) % 243u);
}
