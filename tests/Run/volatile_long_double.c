/* Volatile objects of type long double (C17 6.7.3p7): reads, assignments and
   compound assignments, through names, members, subscripts and pointers. The
   value of an assignment is the value stored (6.5.16p3). The exit status is
   the number of right results, 42 with the constant at the end. */
struct s { int x; volatile long double q; };
static volatile long double g = 1.5L, a[4] = {1, 2, 3, 4};
static volatile struct { char c; long double q; } w = {1, 0.25L};
static struct s t[2];
union u { volatile long double q; union u *self; };
static int i = 1;
static int next(void) { return ++i; }
static long double sum(const volatile long double *p, int k) {
  long double r = 0;
  for (int j = 0; j < k; j++) r += p[j];
  return r;
}

int main(void) {
  int r = 0;
  volatile long double l;
  long double x;
  l = 7;
  r += g == 1.5L;
  x = g; r += x == 1.5L;
  g = 2; r += g == 2 && x == 1.5L;
  x = l = g = 3.25L; r += x == 3.25L && l == 3.25L && g == 3.25L;
  g += 1; r += g == 4.25L;
  g -= 0.25f; r += g == 4;
  g *= l; r += g == 13;
  g /= 4; r += g == 3.25L;
  r += (g += 2) == 5.25L;
  g = g + 1 == 6.25L; r += g == 1;
  g = -l; r += g == -3.25L && (int)l == 3 && !!l;
  a[i] = a[i + 1]; r += a[1] == 3;
  a[i] += next(); r += a[1] == 5 || a[2] == 5;
  a[3] += a[0] += 1; r += a[0] == 2 && a[3] == 6;
  w.q += w.c; r += w.q == 1.25L;
  t[1].q = 9; t[1].q /= 2; r += t[1].q == 4.5L && t[0].q == 0;
  { struct s *p = t; p->q = p[1].q; p->q *= 2; r += p->q == 9 && (&t[0])->q == 9; }
  { volatile long double *p = &a[1]; *p = 8; p[1] = 1; r += *p == 8 && *(p + 1) == 1; p++; *p = 2; r += a[2] == 2; *(p + 1) = 5; r += a[3] == 5; }
  a[0] = 1, a[1] = 2, a[2] = 3, a[3] = 4; r += sum(a, 4) == 10;
  g = 1; ++g; ++g; r += g == 3 && --g == 2 && --g == 1;
  { int k = 5; k += l; r += k == 8; }
  { float f = 1; f += g; double d = g; d *= l; r += f == 2 && d == 3.25; }
  g = 10; r += g > l && l < g && g != l;
  r += sizeof(g += 1) == sizeof(long double) && g == 10;
  /* the first half that is stored changes the pointer that the lvalue reads */
  { union u v; v.self = &v; union u *p = &v; p->self->q = 3; r += v.q == 3; }
  return r + 15;
}
