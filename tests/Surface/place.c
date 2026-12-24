#define T(c) do { n++; if (!(c)) return n; } while (0)
/* The object that an assignment stores is determined once (C17 6.5.16p3,
   6.5.16.2p3): bit-fields and compound assignments whose lvalue reads what the
   assignment stores, or has side effects, one in the operands of another, in
   arguments and in calls. */
struct b { unsigned n : 12, w : 4; signed s : 5; _Bool f : 1; unsigned k : 10; };
struct in { int id; struct b b; struct b *to; } g[3];
struct b v[300], *pv[2];
union u { union u *q; struct { unsigned a : 8, b : 24; } s; unsigned char c[8]; } x;
double d[4]; float f[4]; int k[4];
int take(int a, int b, int c) { return a * 10000 + b * 100 + c; }
int set(int i, int z) { v[i].n = z; g[i].b.k = z; return v[i].n; }
double add(double *p, double z) { *p++ += z; return p[-1]; }
int main(void) {
  int n = 0, i, j; double *p, *q; int *ip;
  /* the bit-field chooses its own element */
  v[v[0].n].n = 257; T(v[0].n == 257 && v[1].n == 0 && v[257].n == 0);
  v[v[1].n + 1].n += 258; T(v[1].n == 258 && v[2].n == 0);
  v[2].n = 2; T(v[v[2].n].n++ == 2 && v[2].n == 3); v[2].n = 2; T(--v[v[2].n].n == 1 && v[2].n == 1);
  v[3].n = 3; T((v[v[3].n].n <<= 11) == 2048 && v[3].n == 2048 && v[3].w == 0);
  /* the pointer lies in the bytes of the bit-field */
  x.q = &x; x.q->s.b = 0x123456; T(x.s.b == 0x123456 && x.c[1] == 0x56 && x.c[3] == 0x12);
  x.q = &x; j = x.q->s.a; x.q->s.a ^= 255; T(x.s.a == (j ^ 255));
  /* one on the right of another */
  i = 4; v[i].n = v[i + 1].n = v[i + 2].n = 4097; T(v[4].n == 1 && v[5].n == 1 && v[6].n == 1);
  v[i].w = (v[i + 1].w = 9) + (v[i + 2].w = 5); T(v[4].w == 14 && v[5].w == 9 && v[6].w == 5);
  v[i].n += v[i + 1].n -= v[i + 2].n += 7; T(v[6].n == 8 && v[5].n == 4089 && v[4].n == 4090);
  v[i].s = -(v[i + 1].s = 15); T(v[4].s == -15 && v[5].s == 15 && v[4].n == 4090 && v[4].w == 14);
  T((v[i].f = v[i + 1].k = 512) == 1 && v[4].f == 1 && v[5].k == 512);
  /* through a pointer in a structure, which an element of an array names */
  g[0].to = &g[1].b; g[1].to = &g[2].b; pv[0] = &v[8]; pv[1] = &v[9];
  v[7].n = 1, g[v[7].n].to->n = 77; T(g[2].b.n == 77);
  pv[v[7].n]->n = 5; pv[v[7].n]->n += 6; T(v[9].n == 11 && v[8].n == 0);
  g[0].to->w = g[1].to->w = 3; T(g[1].b.w == 3 && g[2].b.w == 3);
  /* in the arguments of a call (6.5.2.2p10) and in the functions called */
  T(take(v[10].n = 1, v[11].n = 2, v[12].n = 3) == 10203 && v[10].n + v[11].n * 10 + v[12].n * 100 == 321);
  T(take(v[10].n++, v[11].n += 5, --v[12].n) == 10702 && v[10].n == 2);
  i = 2; T((v[i + 11].n = set(i, 30) + set(i - 1, 40)) == 70 && v[2].n == 30 && v[1].n == 40 && v[13].n == 70);
  v[14].n = 1; i = 14; v[i].n += set(0, 5) * set(1, 6); T(v[14].n == 31 && g[1].b.k == 6 && g[0].b.k == 5);
  /* `p++` and `p--` in the lvalue of a compound assignment of a floating type */
  for (i = 0; i < 4; i++) { d[i] = i + 1; f[i] = i + 1; k[i] = 10 * i + 7; }
  p = d; *p++ += 1.5; *p++ *= 2; *p-- -= 0.5; T(p == d + 1 && d[0] == 2.5 && d[1] == 4 && d[2] == 2.5 && d[3] == 4);
  i = 0; f[i++] /= 2; f[i++] += 0.25; T(i == 2 && f[0] == 0.5f && f[1] == 2.25f);
  ip = k; *ip++ *= 1.5; *ip-- /= 2.0; T(ip == k && k[0] == 10 && k[1] == 8);
  /* the arrays overlap: each element is stored before the next is read */
  d[0] = 1; d[1] = 2; d[2] = 3; d[3] = 4; p = d + 1; q = d;
  for (i = 0; i < 3; i++) *p++ += *q++;
  T(d[0] == 1 && d[1] == 3 && d[2] == 6 && d[3] == 10 && p == d + 4 && q == d + 3);
  p = d; q = d + 1; for (i = 0; i < 3; i++) *p++ -= 0.5 * *q++; T(d[0] == -0.5 && d[1] == 0 && d[2] == 1 && d[3] == 10);
  p = q = d + 3; *p-- += *q--; T(d[3] == 20 && p == d + 2 && q == d + 2);
  /* one in the operand of another, and in a function that it calls */
  p = d; q = d + 2; *p++ += *q++ += 2; T(d[2] == 3 && d[0] == 2.5 && p == d + 1 && q == d + 3);
  *p++ += add(d, 1) + add(d + 3, 1); T(d[0] == 3.5 && d[3] == 21 && d[1] == 24.5 && p == d + 2);
  p = d; T(take(*p++ += 0.5, 0, 0) == 40000 && p == d + 1 && d[0] == 4);
  /* both kinds */
  v[20].n = 1; p = d; *p++ += v[v[20].n + 19].n = 1026; T(d[0] == 1030 && v[20].n == 1026 && v[21].n == 0);
  v[21].n = 1; p = d + 1; v[v[21].n + 20].n = (int)(*p++ -= 0.5); T(v[21].n == 24 && d[1] == 24 && v[22].n == 0);
  return 0;
}
