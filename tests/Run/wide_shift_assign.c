/* Shifts of 64-bit integers as compound assignments (C17 6.5.7, 6.5.16.2):
   to variables and members of variables, with every kind of count. */
#define CHECK(e) do { n++; if (!(e)) return n; } while (0)

static long long gs = -0x123456789abcdefLL;
static unsigned long long gu = 0xfedcba9876543210ULL;
static struct { int pad; struct { long long s; unsigned long long u; } in; } m;
static int calls;

/* changes the object before it is read, and gives the count */
static int count(void) { calls++; gs = -1024; return 3; }

int main(void)
{
  int n = 0;
  signed char c = 4;
  unsigned long long w = 36;
  long long s = -5;
  unsigned long long u = 1;

  u <<= 0; CHECK(u == 1);
  u <<= 31; CHECK(u == 0x80000000ULL);
  u <<= 1; CHECK(u == 0x100000000ULL);
  u <<= 31; CHECK(u == 0x8000000000000000ULL);
  u >>= 63; CHECK(u == 1);
  u = gu; u <<= 32; CHECK(u == 0x7654321000000000ULL);
  u = gu; u >>= 32; CHECK(u == 0xfedcba98ULL);
  u = gu; u <<= c; CHECK(u == 0xedcba98765432100ULL);
  u = gu; u >>= w; CHECK(u == 0xfedcba9ULL);
  u = gu; u <<= w; CHECK(u == 0x6543210000000000ULL);

  s >>= 1; CHECK(s == -3);
  s >>= 0; CHECK(s == -3);
  s >>= 63; CHECK(s == -1);
  s = gs; s >>= 32; CHECK(s == -0x1234568);
  s = gs; s >>= c; CHECK(s == -0x123456789abcdfLL);
  s = gs; s >>= w; CHECK(s == -0x123457);
  s = 3; s <<= 61; CHECK(s == 0x6000000000000000LL);
  s = 3; s <<= w; CHECK(s == 0x3000000000LL);

  m.in.s = gs; m.in.s >>= 40; CHECK(m.in.s == -0x12346);
  m.in.u = 5; m.in.u <<= 40u; CHECK(m.in.u == 0x50000000000ULL);

  gs >>= count(); CHECK(gs == -128 && calls == 1);
  s = 6; CHECK((s <<= 2) == 24 && (s >>= 1) == 12);
  c = 3; s = (c <<= 1LL); CHECK(s == 6 && c == 6);
  return 100 + n;
}
