long collatz(long n) { long c = 0; while (n != 1) { if (n % 2 == 0) n = n / 2; else n = 3 * n + 1; c++; } return c; }
_Bool even(unsigned char c) { return (c & 1) == 0; }
void nop(void) { return; }
int main(void) {
  long c = collatz(27);
  unsigned short h = 0;
  do { h += 7; h <<= 1; } while (h < 1000);
  nop();
  int z = c > 100 && even((unsigned char)h) ? 1 : 2;
  short neg = -3;
  if (neg < 0 || z == 2) z += (int)neg;
  return (int)c + z + (int)h % 5;
}
