/* Volatile objects of 64 bits (C17 6.7.3p7): on RV32 an access is two
   accesses of words (safecc.Front.Wide). */
volatile long long g = 0x123456789LL;
volatile unsigned long long u;
struct s { volatile long long m; } s;
int main(void) {
  int r = 0;
  g += 0x100000000LL; r += (int)(g >> 32);       /* 2 */
  u = g * 3; r += (int)(u % 100);                 /* 0x23456789*3.. */
  volatile long long *p = &g; (*p)++; r += (int)(*p & 15);
  s.m = -1; r += s.m < 0; r += (int)(s.m-- == -1); r += (int)(-s.m);
  volatile double d = 1e10; d /= 4; r += (int)(d / 1e9);
  return r;
}
