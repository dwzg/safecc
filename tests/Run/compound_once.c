/* The left operand of a compound assignment is evaluated only once (C17
   6.5.16.2p3): the object that is read is the one that is stored, also
   where the right operand calls a function that changes which object the
   left operand designates. Whether the left operand is evaluated before or
   after that call is unspecified (6.5.16p3), so each case accepts both:
   element 1 goes from 5 to 6, or element 2 from 20 to 21, and nothing else
   changes. The exit status counts the right cases. */
struct in { short k; double d; };
struct s { int x; unsigned b : 7; signed char c; float f; long long w; struct in n; long double q; };
static int i, idx[4];
static float af[4];
static double ad[4], am[2][4];
static long double aq[4];
static int ai[4];
static short ah[4];
static unsigned char ac[4];
static long long al[4];
static struct s as[4], *ps;
static volatile int av[4];
static volatile double avd[4];
static volatile long long avl[4];
static volatile long double avq[4];
static volatile struct { int z; unsigned b : 6; } avb[4];
static double *pd;
static float *apf[4];
static int z[40], *ap[4], *volatile avp[4];

static int hi(void) { i = 2; idx[1] = 2; return 1; }
static float hf(void) { return hi(); }
static double hd(void) { return hi(); }
static long double hq(void) { return hi(); }
static int si(void) { ps = &as[2]; return 1; }
static double sd(void) { ps = &as[2]; return 1; }
static float pdf(void) { pd = &ad[2]; return 1; }
static int same(double v) { return v; }

#define OK(x, y) (((x) == 6 && (y) == 20) || ((x) == 5 && (y) == 21))
#define INIT(A, S) A[0] S = 1; A[1] S = 5; A[2] S = 20; A[3] S = 1; i = 1; idx[1] = 1
#define T(A, S, E) do { INIT(A, S); A[i] S += E; r += OK(A[1] S, A[2] S) && A[0] S == 1 && A[3] S == 1; } while (0)
#define PS(S, E) do { as[1].S = 5; as[2].S = 20; ps = &as[1]; ps->S += E; r += OK(as[1].S, as[2].S); } while (0)

int main(void) {
  int r = 0;
  T(af, , hf()); T(af, , hi()); T(af, , hd()); T(ad, , hd()); T(ad, , hf()); T(ad, , hq());
  T(aq, , hd()); T(aq, , hq()); T(aq, , hi());
  T(ai, , hi()); T(ai, , hf()); T(ai, , hd()); T(ai, , hq()); T(ah, , hi()); T(ah, , hd());
  T(ac, , hi()); T(ac, , hf()); T(al, , hi()); T(al, , hf()); T(al, , hd());
  T(as, .x, hi()); T(as, .b, hi()); T(as, .b, hf()); T(as, .c, hd()); T(as, .f, hf()); T(as, .w, hi());
  T(as, .n.k, hd()); T(as, .n.d, hd()); T(as, .q, hf());
  T(av, , hi()); T(av, , hd()); T(avd, , hd()); T(avd, , hi()); T(avl, , hi()); T(avq, , hf()); T(avb, .b, hi());
  T(avb, .b, hd());
  PS(x, si()); PS(b, si()); PS(b, sd()); PS(c, si()); PS(f, si()); PS(f, sd()); PS(w, si()); PS(w, sd());
  PS(n.d, sd()); PS(n.k, si()); PS(q, sd());
  /* through a pointer, an array of indices, and two subscripts */
  ad[1] = 5; ad[2] = 20; pd = &ad[1]; *pd += pdf(); r += OK(ad[1], ad[2]);
  ad[1] = 5; ad[2] = 20; pd = &ad[1]; pd[0] += same(pdf()) + 0.0; r += OK(ad[1], ad[2]);
  INIT(af, ); af[idx[1]] += hf(); r += OK(af[1], af[2]);
  INIT(al, ); al[idx[1]] += hf(); r += OK(al[1], al[2]);
  INIT(al, ); al[idx[1]] += hi(); r += OK(al[1], al[2]);
  INIT(am[1], ); am[1][i + 0] += hd(); r += OK(am[1][1], am[1][2]);
  INIT(af, ); apf[1] = &af[1]; apf[2] = &af[2]; *apf[i] += hf(); r += OK(af[1], af[2]);
  /* pointers */
  ap[1] = z + 5; ap[2] = z + 20; i = 1; ap[i] += hi(); r += OK(ap[1] - z, ap[2] - z);
  avp[1] = z + 5; avp[2] = z + 20; i = 1; avp[i] += hi(); r += OK(avp[1] - z, avp[2] - z);
  /* a left operand with an effect: it is evaluated once as well */
  INIT(af, ); int j = 0; af[(j++, i)] += hf(); r += OK(af[1], af[2]) && j == 1;
  INIT(al, ); al[(j++, i)] += hf(); r += OK(al[1], al[2]) && j == 2;
  /* the value is that of the object after the assignment (6.5.16p3) */
  INIT(af, ); float v = (af[i] += hf()); r += v == (af[1] == 6 ? 6 : 21);
  INIT(af, ); af[i] *= hf() + 1; r += (af[1] == 10 && af[2] == 20) || (af[1] == 5 && af[2] == 40);
  INIT(ad, ); ad[i] -= hd(); r += (ad[1] == 4 && ad[2] == 20) || (ad[1] == 5 && ad[2] == 19);
  INIT(ai, ); ai[i] /= hd() + 0.25; r += (ai[1] == 4 && ai[2] == 20) || (ai[1] == 5 && ai[2] == 16);
  return r;
}
