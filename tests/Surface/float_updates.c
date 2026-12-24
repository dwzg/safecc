/* Compound assignment, ++ and -- where an operand has a floating type
   (6.5.16.2, 6.5.3.1, 6.5.2.4), on every form of lvalue: without side effects,
   with those of x++, with a call or an assignment in it, and with a volatile
   access. E1 is evaluated once. */
static int calls;
static double dv[4];
static long double qv[4];
static float fv[4];
static double *at(int i) { calls++; return &dv[i]; }
static long double *qat(int i) { long double t = i; t += 1; calls++; return &qv[i]; }
static double bump(double x) { dv[3] += x; dv[3]++; return dv[3]; }
struct s { char c; float f; double d; long double q; int n; };
static struct s gs;
static struct s *sp(void) { calls++; return &gs; }
int main(void) {
  float f = 1.5f; double d = 2.5; long double q = 3.5L; int n = 7; unsigned char c = 250;
  /* values of the postfix and prefix operators */
  if (f++ != 1.5f || f != 2.5f || f-- != 2.5f || f != 1.5f || ++f != 2.5f || --f != 1.5f) return 1;
  if (d++ != 2.5 || d != 3.5 || d-- != 3.5 || d != 2.5 || ++d != 3.5 || --d != 2.5) return 2;
  if (q++ != 3.5L || q != 4.5L || q-- != 4.5L || q != 3.5L || ++q != 4.5L || --q != 3.5L) return 3;
  /* in the type of the object: 2^24 + 1 is no float, 2^113 + 1 no long double */
  f = 16777216; if (f++ != 16777216 || f != 16777216) return 4;
  q = 0x1p113L; if (q++ != 0x1p113L || q != 0x1p113L || q-- != 0x1p113L || q != 0x1p113L - 1) return 5;
  /* long double on either side */
  q = 1; q += 0.5; q *= 3; q -= 1; q /= 7; if (q != 0.5) return 6;
  d = 1; d += 1.5L; d *= 2.0L; n += 1.75L; c -= 0.5L; f = 3; f /= 2.0L;
  if (d != 5 || n != 8 || c != 249 || f != 1.5f) return 7;
  /* the result has the value after the store */
  if ((n = 3, n *= 1.5) != 4 || (f = 1, f += 0.1) != 1.1f || (d = 1, d += 1e-30L) != 1) return 8;
  /* side effects of the lvalue: once */
  double *p = dv; dv[0] = 1; dv[1] = 2;
  *p++ += 0.5; if (p != dv + 1 || dv[0] != 1.5 || (*p++)++ != 2 || p != dv + 2 || dv[1] != 3) return 9;
  int i = 0; qv[0] = 1; qv[1] = 2;
  qv[i++] *= 2.5; ++qv[i--]; if (i != 0 || qv[0] != 2.5L || qv[1] != 3) return 10;
  calls = 0;
  *at(2) += 1.5; (*at(2))++; --*at(2); at(2)[1] -= 2; *qat(2) += d; (*qat(2))--; sp()->q++; sp()->f += 1; sp()->n += 2.5;
  if (calls != 9 || dv[2] != 1.5 || dv[3] != -2 || qv[2] != d - 1 || gs.q != 1 || gs.f != 1 || gs.n != 2) return 11;
  fv[i = 3] += 2; (*(p = &dv[1])) /= 2; if (i != 3 || fv[3] != 2 || p != dv + 1 || dv[1] != 1.5) return 12;
  /* a volatile access in the lvalue */
  volatile int vi = 1; dv[vi] += 1; dv[vi]--; if (dv[1] != 1.5) return 13;
  /* the right operand calls a function that has such assignments itself */
  dv[3] = 0; d = 1; d += bump(2); q = 1; q *= bump(1); *p++ += bump(1);
  if (d != 4 || q != 5 || dv[3] != 7 || dv[1] != 8.5) return 14;
  q = 1; q += (q == 1 ? 2 : 0) + (gs.q *= 2); if (q != 5 || gs.q != 2) return 15;
  /* nested, and through ?: */
  *(n ? &d : &dv[0]) += 1; if (d != 5) return 16;
  double e = 1; e += d++ * 2; e -= --d; if (e != 6 || d != 5) return 17;
  for (q = 0, i = 0; q < 5; q++) i += q;
  if (i != 10) return 18;
  long double qa[3] = {1, 2, 3}, *qp = qa + 2; *--qp += 1; if (qa[1] != 3) return 19;
  return 0;
}
