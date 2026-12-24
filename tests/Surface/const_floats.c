/* Constant expressions with floating operands (6.6p6, p8): in static
   initializers, with enumeration constants, sizeof and the logical operators,
   and casts of floating constants in integer constant expressions. */
enum { N = 3, M = 4, E = (int)2.9, F = (unsigned char)(2.5f) + 1 };
static double x = N * 1.5, y[N] = {N, M / 2.0, -N * .5}, z = sizeof(int) * 0.5;
static float w = N ? 1.5f : 2;
static int k = N * 2.5, a[(int)3.7];
static long double q = N + 0.5L, r = (N + 1) / 3.0L;
static double u = !N + 1.5, v = (N && M) * 1.5, t = (~N || 0) + 1e-1;
struct b { unsigned b : (int)3.5; };
struct s { int b; long double l; };
static struct s g[2] = {{1, N * 2}, {.l = M ? N - 0.25L : 0}};
int main(void) {
  static const double c = N / 2 + .5;
  if (x != 4.5 || y[0] != 3 || y[1] != 2 || y[2] != -1.5 || z != 2) return 1;
  if (w != 1.5f || k != 7 || sizeof a != N * sizeof(int) || q != 3.5 || r != 4 / 3.0L) return 2;
  if (u != 1.5 || v != 1.5 || t != 1.1 || c != 1.5) return 3;
  struct b h = {15};
  if (h.b != 7 || g[0].b != 1 || g[0].l != 6 || g[1].b || g[1].l != 2.75) return 4;
  switch (E) { case (int)2.1: return E * 10 + F - 23; }
  return 5;
}
