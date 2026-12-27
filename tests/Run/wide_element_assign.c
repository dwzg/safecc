/* Compound assignments to 64-bit elements of arrays, members and objects
   that a pointer designates (C17 6.5.16.2): + - & | ^ with a carry and a
   borrow between the words, for signed and unsigned objects and operands. */
#define CHECK(e) do { n++; if (!(e)) return n; } while (0)

typedef long long ll;
typedef unsigned long long ull;

static ll a[3] = { 0xffffffffLL, -1, 0x7ffffffffffffffeLL };
static ull u[3] = { 0xffffffffffffffffULL, 0, 0x100000000ULL };
static struct s { int pad; ll x; ull y; } t[2];
static int calls;

static ll *where(int i) { calls++; return &a[i]; }
static ll change(void) { calls++; a[0] = 7; return 0xffffffffLL; }

int main(void)
{
  int n = 0, i = 0;
  ll *p = a, r;
  ull *q = &u[1];
  struct s *b = &t[1];

  a[i] += 1; CHECK(a[0] == 0x100000000LL);
  a[i] -= 1; CHECK(a[0] == 0xffffffffLL);
  a[1] += 1; CHECK(a[1] == 0);
  a[1] -= 1; CHECK(a[1] == -1);
  a[2] += 1; CHECK(a[2] == 0x7fffffffffffffffLL);
  a[2] -= a[2]; CHECK(a[2] == 0);
  *p += 0; CHECK(*p == 0xffffffffLL);
  *p += *p; CHECK(*p == 0x1fffffffeLL);
  *p -= -2; CHECK(*p == 0x200000000LL);

  u[i] += 1; CHECK(u[0] == 0);
  u[i] -= 1; CHECK(u[0] == 0xffffffffffffffffULL);
  *q -= 0x100000000ULL; CHECK(*q == 0xffffffff00000000ULL);
  *q += 0xffffffffULL; CHECK(*q == 0xffffffffffffffffULL);
  *q += *q; CHECK(*q == 0xfffffffffffffffeULL);
  u[2] -= 1; CHECK(u[2] == 0xffffffffULL);

  b->x = 0x0123456789abcdefLL; b->y = 0xfedcba9876543210ULL;
  b->x &= 0x00ff00ff00ff00ffLL; CHECK(b->x == 0x0023006700ab00efLL);
  b->x |= 0x1100000000000011LL; CHECK(b->x == 0x1123006700ab00ffLL);
  b->x ^= -1; CHECK(b->x == ~0x1123006700ab00ffLL);
  b->y &= 0xffffffffULL; CHECK(b->y == 0x76543210ULL);
  b->y |= 1ULL << 63; CHECK(b->y == 0x8000000076543210ULL);
  b->y ^= b->y; CHECK(b->y == 0);

  /* the kinds of the object, the operation and the operand differ */
  a[1] = -5; a[1] += 3ULL; CHECK(a[1] == -2);
  u[1] = 1; u[1] += -3; CHECK(u[1] == 0xfffffffffffffffeULL);
  u[1] -= 'a'; CHECK(u[1] == 0xffffffffffffff9dULL);

  /* the value of the assignment, one evaluation of the left operand, and
     the right one before the object is read */
  r = (a[1] += 10); CHECK(r == 8 && a[1] == 8);
  *where(1) -= 9; CHECK(a[1] == -1 && calls == 1);
  a[0] += change(); CHECK(a[0] == 0x100000006LL && calls == 2);
  p[i++] ^= 6; CHECK(a[0] == 0x100000000LL && i == 1);
  r = a[1]++; CHECK(r == -1 && a[1] == 0);
  r = --a[1]; CHECK(r == -1 && a[1] == -1);
  return 100 + n;
}
