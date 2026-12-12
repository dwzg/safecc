/* Initializers with elided braces (C17 6.7.9p20) and designators that
   continue in the enclosing aggregate (6.7.9p17-p18); unions, whose other
   member overrides what was listed before (6.7.9p19), with the rest
   initialized implicitly (6.7.9p21). */
static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }
struct in { int a[2]; int b; };
struct out { struct in x[2]; int y; char s[4]; };
union u { struct in s; long l; unsigned char c[8]; };
static struct out g1 = {1, 2, 3, {4, 5}, 6, "ab"};
static struct out g2 = {.x[1].a[1] = 8, 9, .y = 3, .s = {'x'}};
static struct out g3 = {{{{1}}}, 5};
static int g4[][2] = {1, 2, 3, {4}, 5};
static union u g5 = {{{1, 2}, 3}};
static union u g6 = {.c = {1, 2}, .c[1] = 7};
static union u g7 = {1, 2, 3};
static struct { int n; union u u[2]; } g8 = {5, {{.l = 9}, {{{1}}}}};
static char g9[][3] = {"a", {'b', 'c'}, "de", [5] = "f"};
static union u g10 = {.l = -1, .c = {1}};
static struct { union u u; int z; } g11 = {.u.l = -1, .u.c[0] = 3, .z = 1};
static union u g12 = {.c = {1, 2, 3}, .s.b = 5};
static int g13[3] = {[2] = 1, [0] = 2, [2] = 3};
static int sumo(const struct out *o) {
  return o->x[0].a[0] + 2 * o->x[0].a[1] + 3 * o->x[0].b + 4 * o->x[1].a[0] + 5 * o->x[1].a[1] + 6 * o->x[1].b
    + 7 * o->y + 8 * o->s[0] + 9 * o->s[1] + 10 * o->s[2];
}
int main(void) {
  mix(sumo(&g1)); mix(sumo(&g2)); mix(sumo(&g3));
  mix(sizeof g4 / sizeof g4[0]); mix(g4[0][0] + 2 * g4[0][1] + 3 * g4[1][0] + 4 * g4[1][1] + 5 * g4[2][0] + 6 * g4[2][1]);
  mix(g5.s.a[0] + g5.s.a[1] * 2 + g5.s.b * 3); mix(g6.c[0] + g6.c[1] * 2 + g6.c[2]);
  mix(g7.s.a[0] + g7.s.a[1] * 2 + g7.s.b * 3);
  mix(g8.n + g8.u[0].l * 2 + g8.u[1].s.a[0] * 3 + g8.u[1].s.b);
  mix(sizeof g9 / sizeof g9[0]); mix(g9[0][0] + g9[1][1] * 2 + g9[2][1] * 3 + g9[5][0] * 4 + g9[3][0] + g9[1][2]);
  mix(g10.c[0] + g10.c[1] + g10.c[7]); mix(g11.u.c[0] + g11.u.c[1] + g11.z);
  mix(g12.s.a[0] + g12.s.b); mix(g13[0] * 10 + g13[1] + g13[2]);
  struct out a1 = {1, 2, 3, {4, 5}, 6, "ab"};
  struct out a2 = {.x[1].a[1] = 8, 9, .y = 3, .s = {'x'}};
  struct out a3 = {{{{1}}}, 5};
  int a4[][2] = {1, 2, 3, {4}, 5};
  union u a5 = {{{1, 2}, 3}};
  union u a6 = {.c = {1, 2}, .c[1] = 7};
  union u a7 = {1, 2, 3};
  char a9[][3] = {"a", {'b', 'c'}, "de", [5] = "f"};
  union u a13 = {.l = -1, .c = {1}};
  struct { union u u; int z; } a14 = {.u.l = -1, .u.c[0] = 3, .z = 1};
  union u a15 = {.c = {1, 2, 3}, .s.b = 5};
  mix(a13.c[0] + a13.c[1] + a13.c[7]); mix(a14.u.c[0] + a14.u.c[1] + a14.z); mix(a15.s.a[0] + a15.s.b);
  struct in i1 = {{1, 2}, 3};
  struct out a10 = {i1, i1, 4};
  struct out a11 = {.x = {[1] = i1}, .y = i1.b};
  struct out a12 = {{i1, {7, 8, 9}}, 1, {"xyz"}};
  mix(sumo(&a1)); mix(sumo(&a2)); mix(sumo(&a3));
  mix(sizeof a4 / sizeof a4[0]); mix(a4[0][0] + 2 * a4[0][1] + 3 * a4[1][0] + 4 * a4[1][1] + 5 * a4[2][0] + 6 * a4[2][1]);
  mix(a5.s.a[0] + a5.s.a[1] * 2 + a5.s.b * 3); mix(a6.c[0] + a6.c[1] * 2 + a6.c[2]);
  mix(a7.s.a[0] + a7.s.a[1] * 2 + a7.s.b * 3);
  mix(sizeof a9 / sizeof a9[0]); mix(a9[0][0] + a9[1][1] * 2 + a9[2][1] * 3 + a9[5][0] * 4 + a9[3][0] + a9[1][2]);
  mix(sumo(&a10)); mix(sumo(&a11)); mix(sumo(&a12));
  return h % 251;
}
