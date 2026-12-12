/* 64-bit integers where the lowering for RV32 (safecc.Front.Wide) has
   work to do other than an operator: compound assignment and increment
   (C17 6.5.16.2, 6.5.2.4, 6.5.3.1), switch (6.8.4.2), controlling
   expressions, pointer arithmetic (6.5.6p8), calls, initializers
   (6.7.9), unions and conversions from and to pointers (6.3.2.3). */
typedef long long ll;
typedef unsigned long long ull;

struct rec { char c; ll v; ull w[2]; };
union pun { ull u; unsigned w[2]; unsigned char b[8]; };

static ll gl = -5000000000LL;
static ull gt[3] = { 1, 0x100000000ULL, 0xffffffffffffffffULL };
static struct rec gr = { 'x', 1LL << 40, { 7, 0x8000000000000000ULL } };
static const ll *gp = &gl;
static int calls;

static ll *where(ll *p) { calls++; return p; }
static ll twice(ll x) { return x * 2; }
static ull mixed(int a, ull b, short c, ll d) { return (ull)a + b + (ull)c + (ull)d; }
static struct rec bump(struct rec r) { r.v += 1; r.w[1] >>= 4; return r; }

static int kind(ll x) {
  switch (x) {
  case 0: return 1;
  case 0x100000000LL: return 2;
  case -1: return 3;
  case 5000000000LL:
    switch ((int)(x % 7)) { case 0: return 40; case 1: return 41; default: return 42; }
  case 1:
  case 2: return 5;
  default: return 6;
  }
}

static int fall(ull x) {
  int r = 0;
  switch (x) {
  case 0xffffffffffffffffULL: r += 1;
  case 3: r += 2; break;
  case 4: r += 4;
  }
  return r;
}

int main(void) {
  int r = 0, i = 3;
  unsigned char ch = 250;
  ll a = 10, b;
  ull u = 0xfffffffffULL;
  ll arr[4] = { 1, 2, 3, 4 };
  union pun p;
  int tab[5] = { 10, 20, 30, 40, 50 };
  int *q = tab;
  ll (*fp)(ll) = twice;

  /* compound assignment, the left operand evaluated once */
  a += 5; a -= 20; a *= -3; a /= 2; a %= 5;        /* 15, -5, 15, 7, 2 */
  r += (int)a;
  a <<= 33; a >>= 30; a |= 1; a &= 0xff; a ^= 0x30;   /* 16, 17, 17, 33 */
  r += (int)a;
  *where(&arr[1]) += 40;
  *where(arr + 2) <<= 1LL;
  r += (int)(arr[1] + arr[2]) + calls;              /* 42 + 6 + 2 */
  i += 5000000000LL;                                /* int op= long long */
  ch += 0x100000007ULL;                             /* 250 + 7 wraps to 1 */
  r += (i == 705032707) + ch;
  u += 1; r += (int)(u >> 36);
  b = a++; r += (int)(a - b);
  b = --a; r += (int)(a - b);
  u = 0; u--; r += (u == 0xffffffffffffffffULL);
  u++; r += (u == 0);
  i = 2; i <<= 2LL; r += i;                          /* a wide count */

  /* switch */
  r += kind(0) + kind(0x100000000LL) + kind(-1) + kind(5000000000LL) + kind(2) + kind(77);
  r += fall(0xffffffffffffffffULL) + fall(3) + fall(4) + fall(5);

  /* controlling expressions */
  a = 0x100000000LL;
  if (a) r += 1;
  if (!a) r += 100;
  r += a && 1;
  r += (a ? 2 : 3);
  for (b = 3; b; b--) r += 1;
  while (a) a >>= 8;
  do { a++; } while (a < 3);
  r += (int)a;

  /* pointers */
  a = 3;
  r += q[a] + *(q + (a - 2LL));
  q += a; r += *q;
  q -= 1LL; r += *q;
  u = (ull)(void *)q;
  r += ((int *)u == q);
  r += ((void *)(ull)0 == (void *)0);

  /* calls, globals, structures, unions */
  r += (int)fp(twice(gl) / 1000000000LL);
  r += (int)(mixed(-1, gt[1], -2, 3) >> 32);
  r += (int)(gt[2] + gt[0]);
  gr = bump(gr);
  r += (int)(gr.v >> 40) + (int)(gr.v & 1) + (int)(gr.w[1] >> 56) + gr.c % 7;
  r += (*gp < 0);
  p.u = 0x0102030405060708ULL;
  r += p.b[0] + p.b[7] + (p.w[1] == 0x01020304u);
  r += (int)sizeof(struct rec) + (int)_Alignof(ll);
  return r % 256;
}
