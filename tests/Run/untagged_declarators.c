/* Several declarators after the definition of a structure or union type without a tag, with
   qualifiers or `typedef`, in a block (C17 6.7p3, 6.7.2.3p5, p6): all declare the same new type,
   whatever types without a tag the block defined before. */
int main(void) {
  struct { unsigned char a; } q = { 1 };
  const struct { int a; } v = { 1 }, w = { 300 }, *p = &w;       /* not of the type of `q` */
  typedef struct { long long b; char c; } T, *P, A[2];
  A arr = { { 1000, 2 }, { 2000, 3 } };
  P at = arr + 1;
  volatile union { short s; long long l; } x = { 5 }, y[2] = { { 6 }, { 7 } };
  struct { char d[3]; } r, *rp = &r;
  int n = sizeof w == sizeof(int) && sizeof q == 1 && sizeof x == sizeof(long long)
          && sizeof y == 2 * sizeof x && sizeof *rp == 3 && sizeof(T) == sizeof arr[0];
  rp->d[2] = 8;
  {
    const struct { short a; } v = { 9 }, *in = &v;               /* a new type in the inner block */
    n += in->a + (int)sizeof *in;                                /* 1 + 9 + 2 = 12 */
  }
  for (const struct { int k; } lo = { 1 }, hi = { 4 }, *e = &hi; n < 12 + e->k - lo.k; ) n++;   /* 15 */
  return n + (p->a - 290) + v.a + q.a + (int)(at->b / 1000) + at->c + x.s + y[1].s - 7 + r.d[2] - 3;
  /* 15 + 10 + 1 + 1 + 2 + 3 + 5 + 7 - 7 + 8 - 3 = 42 */
}
