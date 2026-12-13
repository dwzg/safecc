/* 64-bit integers. For RV32 they are pairs of words, structures that the
   functions of Front.Wide take and return as values (C17 6.5.2.2p4,
   6.8.6.4p3). */
static long long mix(long long a, unsigned long long b) { return a * 3 + (long long)(b >> 33); }
int main(void) {
  unsigned long long w = 1;
  w <<= 40;
  w |= 5;
  long long s = -7;
  s /= 2;
  long long m = mix(s, w);
  return (w == 1099511627781ull) + (s == -3) + (m == 119) + (int)(w % 7);
}
