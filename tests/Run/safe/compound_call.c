/* A compound assignment whose right operand calls a function that changes
   the object: the object is read after the call (C17 6.5.16.2p3). */
static int x;
static unsigned char c;
static long long w;
static struct { int m; int a[3]; } s;
static int gx(void) { x = 10; return 1; }
static int gc(void) { c = 250; return 10; }
static int gw(void) { w = 1LL << 40; return 1; }
static int gm(void) { s.m = 30; return 4; }
static int ga(void) { s.a[1] = 7; return 5; }
static int out(int *p) { *p = 40; return 2; }
int main(void) {
  int r = 0, l = 1;
  x = 1; x += gx(); r += x == 11;
  x = 1; x <<= gx(); r += x == 20;
  c = 1; c += (unsigned char)gc(); r += c == 4;
  w = 1; w -= gw(); r += w == (1LL << 40) - 1;
  s.m = 1; s.m *= gm(); r += s.m == 120;
  s.a[1] = 1; s.a[1] += ga(); r += s.a[1] == 12;
  l += out(&l); r += l == 42;
  return r;
}
