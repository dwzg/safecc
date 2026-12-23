/* A compound assignment whose right operand calls a function that changes
   the object (C17 6.5.16.2p3): with respect to the call the operation is a
   single evaluation, so the body of the function does not run between the
   read of the object and the store, and the read sees what it stored. No
   case depends on the order in which the address of the object and the
   right operand are evaluated (6.5.16p3). The exit status counts the right
   results. */
struct s { char c; int i; long long w; double d; unsigned b : 5; int n : 7; };

static int x;
static unsigned u;
static unsigned char uc;
static signed char sc;
static short sh;
static long long ll;
static unsigned long long ull;
static _Bool bo;
static float f;
static double d;
static long double ld;
static int a[4];
static int *p;
static struct s st, *q = &st;
static volatile int vx;
static volatile long long vll;
static volatile double vd;
static int *volatile vp;
static volatile struct { unsigned b : 6; } vb;

static int gx(void) { x = 10; return 1; }
static int gneg(void) { x = -20; return 3; }
static unsigned gu(void) { u = 0xfffffff0u; return 0x20; }
static int guc(void) { uc = 250; return 10; }
static int gsc(void) { sc = -100; return 50; }
static int gsh(void) { sh = 300; return 200; }
static long long gll(void) { ll = 1LL << 40; return 1; }
static int gllx(void) { ll = -5000000000LL; return 3; }
static unsigned gull(void) { ull = 0x100000001ULL; return 33; }
static int gbo(void) { bo = 0; return 0; }
static int gbo1(void) { bo = 1; return 1; }
static float gf(void) { f = 2.5f; return 0.25f; }
static double gd(void) { d = 10.5; return 0.5; }
static int gdi(void) { d = 100; return 8; }
static double gxd(void) { x = 7; return 2.5; }
static double gsd(void) { st.d = 9; return 4; }
static long double gld(void) { ld = 3; return 0.5L; }
static long double gfl(void) { f = 12; return 5; }
static int ga(void) { a[2] = 40; return 2; }
static int gp(void) { p = a + 1; return 2; }
static int gpm(void) { p = a + 3; return 1; }
static int gi(void) { q->i = 1000; return 24; }
static long long gw(void) { q->w = 1LL << 33; return 1LL << 32; }
static int gb(void) { st.b = 30; return 5; }
static int gn(void) { q->n = -30; return 4; }
static double gbd(void) { st.b = 9; return 2.5; }
static int gvx(void) { vx = 10; return 1; }
static int gvll(void) { vll = 1LL << 35; return 1; }
static double gvd(void) { vd = 6; return 1.5; }
static int gvp(void) { vp = a + 1; return 1; }
static int gvb(void) { vb.b = 33; return 32; }
static int same(int v) { return v; }
static int *at(int i) { return &a[i]; }
/* the operand calls a function that itself makes such an assignment */
static int gg(void) { x = 100; x += gx(); return x; }
static int rec(int n) { static int t; if (n == 0) { t = 1; return 1; } t += rec(n - 1); return t; }

int main(void) {
  int r = 0;
  x = 1; x += gx(); r += x == 11;
  x = 1; r += (x -= gx()) == 9;
  x = 1; x *= gneg(); r += x == -60;
  x = 1; x /= gneg(); r += x == -6;
  x = 1; x %= gneg(); r += x == -2;
  x = 1; x <<= gx(); r += x == 20;
  x = 1; x |= gx() + 3; r += x == 14;
  x = 1; x += same(gx()) + 5; r += x == 16;
  x = 1; x += (gx(), 2); r += x == 12;
  x = 1; x += gx() ? 3 : 4; r += x == 13;
  x = 1; x += gg(); r += x == 22;
  u = 1; u += gu(); r += u == 0x10;
  uc = 1; uc += guc(); r += uc == 4;
  uc = 1; uc >>= guc() - 8; r += uc == 62;
  sc = 1; sc += gsc(); r += sc == -50;
  sh = 1; sh *= gsh(); r += sh == (short)60000;
  ll = 1; ll += gll(); r += ll == (1LL << 40) + 1;
  ll = 1; ll /= gllx(); r += ll == -1666666666LL;
  ll = 1; r += (ll -= gll()) == (1LL << 40) - 1;
  ull = 1; ull <<= gull(); r += ull == 0x200000000ULL;
  ull = 1; ull ^= gull(); r += ull == 0x100000020ULL;
  bo = 1; bo += gbo(); r += bo == 0;
  bo = 0; bo &= gbo1(); r += bo == 1;
  bo = 0; bo -= gbo1(); r += bo == 0;
  f = 1; f += gf(); r += f == 2.75f;
  f = 1; f /= gf(); r += f == 10;
  d = 1; d += gd(); r += d == 11;
  d = 1; d -= gd(); r += d == 10;
  d = 1; d /= gd(); r += d == 21;
  d = 1; d *= gdi(); r += d == 800;
  d = 1; r += (d -= gdi()) == 92;
  x = 1; x += gxd(); r += x == 9;
  x = 1; x -= gxd(); r += x == 4;
  ld = 1; ld += gld(); r += ld == 3.5L;
  ld = 1; ld -= gld(); r += ld == 2.5L;
  ld = 1; ld *= gld(); r += ld == 1.5L;
  ld = 1; ld /= gld(); r += ld == 6;
  f = 1; f -= gfl(); r += f == 7;
  a[2] = 1; a[2] += ga(); r += a[2] == 42;
  a[2] = 1; *at(2) -= ga(); r += a[2] == 38;
  p = a; p += gp(); r += p == a + 3;
  p = a; r += (p -= gpm()) == a + 2;
  q->i = 1; q->i += gi(); r += q->i == 1024;
  q->w = 1; q->w += gw(); r += q->w == 3LL << 32;
  q->d = 1; q->d /= gsd(); r += q->d == 2.25;
  st.b = 1; st.b += gb(); r += st.b == 3;
  q->b = 1; r += (q->b -= gb()) == 25;
  st.n = 1; st.n += gn(); r += st.n == -26;
  q->n = 1; q->n *= gn() - 2; r += q->n == -60;
  st.b = 1; st.b *= gbd(); r += st.b == 22;
  vx = 1; vx += gvx(); r += vx == 11;
  vll = 1; vll += gvll(); r += vll == (1LL << 35) + 1;
  vd = 1; vd -= gvd(); r += vd == 4.5;
  vp = a; vp += gvp(); r += vp == a + 2;
  vb.b = 1; vb.b |= gvb(); r += vb.b == 33;
  vb.b = 1; vb.b -= gvb(); r += vb.b == 1;
  r += rec(3) == 8;
  /* the value of a postfix operator is the one before (6.5.2.4p2) */
  x = 5; r += x++ == 5; r += ++x == 7; r += x-- == 7; r += --x == 5;
  d = 5; r += d++ == 5; r += --d == 5;
  return r;
}
