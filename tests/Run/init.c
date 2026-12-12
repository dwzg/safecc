/* Initialization (C17 6.7.9): designators, elided braces, string literals,
   arrays of unknown size, and the zeros of what is left out; for objects
   with static and with automatic storage duration. */
static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

struct point { int x, y; };
struct line { struct point from, to; int width; };
struct tagged { int tag; union { int i; char c[4]; } u; short tail[3]; };

static int g1[5] = {1, 2};
static int g2[] = {[3] = 7, 8, [1] = 5};
static char g3[] = "static";
static char g4[3] = "abc";                    /* no room for the null character */
static char g5[8] = {'x', 'y'};
static int g6[2][3] = {{1}, {4, 5}};
static int g7[2][3] = {1, 2, 3, 4};
static struct line g8 = {.to = {.y = 9}, .width = 2};
static struct line g9 = {1, 2, 3};
static struct point g10[] = {{1, 2}, {.y = 4}, [3] = {5, 6}};
static struct tagged g11 = {1, {.c = "ab"}, {7, [2] = 9}};
static struct tagged g12 = {.u.i = 258, .tail[1] = 4};
static const char *g13[] = {"one", "two", "three"};
static int g14 = sizeof g13 / sizeof g13[0];
static int g15 = {42};
static int *g16 = &g1[1];
static char *g17 = g3 + 2;
static struct point *g18 = &g10[3];
static int *g19[2] = {&g8.to.y, g2 + 4};
static long g20 = (long)1 << 20 | 3;
static unsigned char g21 = -1;
static int g22;

static int sumi(const int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s = s * 3 + p[i]; return s; }

int main(void) {
  mix(sumi(g1, 5)); mix(sizeof g2 / sizeof g2[0]); mix(sumi(g2, 5));
  mix(sizeof g3); mix(g3[5]); mix(g3[6]); mix(sizeof g4); mix(g4[2]); mix(g5[1] + g5[2] + g5[7]);
  mix(sumi(&g6[0][0], 6)); mix(sumi(&g7[0][0], 6));
  mix(g8.from.x + g8.from.y + g8.to.x); mix(g8.to.y * 10 + g8.width);
  mix(g9.from.x * 100 + g9.from.y * 10 + g9.to.x); mix(g9.to.y + g9.width);
  mix(sizeof g10 / sizeof g10[0]); mix(g10[1].x * 10 + g10[1].y); mix(g10[2].x + g10[2].y); mix(g10[3].y);
  mix(g11.tag); mix(g11.u.c[1]); mix(g11.u.c[2]); mix(g11.tail[0] + g11.tail[1] + g11.tail[2]);
  mix(g12.tag); mix(g12.u.c[0] + g12.u.c[1]); mix(g12.tail[0] + g12.tail[1] * 2);
  mix(g13[1][1]); mix(g13[2][4]); mix(g14); mix(g15);
  mix(*g16); mix(*g17); mix(g18->x); mix(*g19[0] + *g19[1]); mix(g20); mix(g21); mix(g22);
  /* the same with automatic storage duration */
  int a1[5] = {1, 2};
  int a2[] = {[3] = 7, 8, [1] = 5};
  char a3[] = "auto";
  char a4[3] = "abc";
  char a5[8] = {'x', 'y'};
  int a6[2][3] = {{1}, {4, 5}};
  int a7[2][3] = {1, 2, 3, 4};
  struct line a8 = {.to = {.y = 9}, .width = 2};
  struct line a9 = {1, 2, 3};
  struct point a10[] = {{1, 2}, {.y = 4}, [3] = {5, 6}};
  struct tagged a11 = {1, {.c = "ab"}, {7, [2] = 9}};
  struct tagged a12 = {.u.i = 258, .tail[1] = 4};
  const char *a13[] = {"one", "two", "three"};
  int a15 = {42};
  int n = 3;
  int a16[4] = {n, n * n, [3] = n + 1};        /* not constant expressions */
  struct point a17 = a10[0];                   /* a structure value */
  struct line a18 = {a17, a10[3], n};          /* structure values in a list */
  struct line a19 = {a17, 7, 8};               /* one, then elided braces */
  int a20[3] = {[2] = 1, [0] = 2, [2] = 3};    /* the later initializer overrides */
  mix(sumi(a1, 5)); mix(sizeof a2 / sizeof a2[0]); mix(sumi(a2, 5));
  mix(sizeof a3); mix(a3[3]); mix(a3[4]); mix(sizeof a4); mix(a4[2]); mix(a5[1] + a5[2] + a5[7]);
  mix(sumi(&a6[0][0], 6)); mix(sumi(&a7[0][0], 6));
  mix(a8.from.x + a8.from.y + a8.to.x); mix(a8.to.y * 10 + a8.width);
  mix(a9.from.x * 100 + a9.from.y * 10 + a9.to.x); mix(a9.to.y + a9.width);
  mix(sizeof a10 / sizeof a10[0]); mix(a10[1].x * 10 + a10[1].y); mix(a10[2].x + a10[2].y); mix(a10[3].y);
  mix(a11.tag); mix(a11.u.c[1]); mix(a11.u.c[2]); mix(a11.tail[0] + a11.tail[1] + a11.tail[2]);
  mix(a12.tag); mix(a12.u.c[0] + a12.u.c[1]); mix(a12.tail[0] + a12.tail[1] * 2);
  mix(a13[1][1]); mix(a13[2][4]); mix(a15);
  mix(sumi(a16, 4)); mix(a17.x + a17.y); mix(a18.to.x * 10 + a18.width + a18.from.y);
  mix(a19.from.x + a19.to.x * 10 + a19.to.y * 100 + a19.width); mix(sumi(a20, 3));
  mix(sizeof a20);
  return h % 251;
}
