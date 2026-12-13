/* 64-bit integers: in the profile for RV64. For RV32 they are pairs of
   words (Front.Wide), which the profile does not have. */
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
