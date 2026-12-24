/* C17 6.5.16.1p2: assignment of structures and unions of many sizes and
   alignments, through pointers, parameters and results. The bytes around a
   copy stay as they are. The compiler copies by words, halfwords or bytes,
   as the alignment allows. */
#define TYPE(n, T, k) \
  struct s##n { T v[k]; }; \
  struct g##n { unsigned char lo; struct s##n s; unsigned char hi; }; \
  static struct s##n f##n(struct s##n x, int i) { x.v[i % (k)]++; return x; } \
  static int t##n(void) { \
    struct g##n a = {1, {{0}}, 2}, b[3] = {{3, {{0}}, 4}, {5, {{0}}, 6}, {7, {{0}}, 8}}; \
    struct s##n *p = &b[1].s, x; \
    for (int i = 0; i < (k); i++) a.s.v[i] = (T)(17 * i + n); \
    x = a.s; *p = x; *p = *p; b[2].s = f##n(*p, 1); b[0] = b[2]; \
    for (int i = 0; i < (k); i++) { \
      if (b[1].s.v[i] != (T)(17 * i + n)) return 1; \
      if (b[0].s.v[i] != (T)(17 * i + n + (i == 1 % (k)))) return 1; \
    } \
    return a.lo != 1 || a.hi != 2 || b[0].lo != 7 || b[0].hi != 8 || b[1].lo != 5 || b[1].hi != 6; \
  }
TYPE(1, unsigned char, 1)
TYPE(2, unsigned char, 2)
TYPE(3, unsigned char, 3)
TYPE(4, unsigned char, 9)
TYPE(5, short, 1)
TYPE(6, short, 3)
TYPE(7, unsigned short, 7)
TYPE(8, int, 1)
TYPE(9, int, 3)
TYPE(10, unsigned, 5)
TYPE(11, long, 2)
TYPE(12, long long, 1)
TYPE(13, long long, 3)
TYPE(14, unsigned char, 300)
TYPE(15, int, 700)

/* members of different alignments, with padding, and a stricter alignment
   than any member needs (6.7.5) */
struct inner { char c; short s; };
struct mix { char c; struct inner i[2]; long long q; _Alignas(16) char z; union { int i; char b[6]; } u; };

static struct mix pass(int n, struct mix m, struct inner i) {
  if (n > 0) return pass(n - 1, m, i);
  m.i[1] = i;
  return m;
}

int main(void) {
  if (t1()) return 1;
  if (t2()) return 2;
  if (t3()) return 3;
  if (t4()) return 4;
  if (t5()) return 5;
  if (t6()) return 6;
  if (t7()) return 7;
  if (t8()) return 8;
  if (t9()) return 9;
  if (t10()) return 10;
  if (t11()) return 11;
  if (t12()) return 12;
  if (t13()) return 13;
  if (t14()) return 14;
  if (t15()) return 15;
  struct mix m = {1, {{2, 3}, {4, 5}}, -6, 7, {8}}, k[2];
  k[1] = pass(3, m, m.i[0]);
  k[0] = k[1];
  if (k[0].c != 1 || k[0].i[0].s != 3 || k[0].i[1].c != 2 || k[0].i[1].s != 3) return 16;
  if (k[0].q != -6 || k[0].z != 7 || k[0].u.i != 8) return 17;
  return 0;
}
