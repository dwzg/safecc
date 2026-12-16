/* The operators on every integer type: conversions, unsigned wrap-around,
   shifts, logical operators and their short circuit, compound assignment,
   increments, the comma and the conditional operator. */
static unsigned char low(unsigned x) { return (unsigned char)x; }
int main(void) {
  unsigned u = 4000000000u;
  u += 500000000u;
  unsigned long w = 1;
  w <<= 20;
  w |= 5;
  long sll = -7;
  sll /= 2;
  short sh = 300;
  sh *= 3;
  signed char sc = (signed char)200;
  _Bool b = u > 100;
  int n = 0;
  int r = (n != 0 && 10 / n > 1) || (n == 0);
  int c = (n++, n++, n);
  char ch = 'a';
  ch += 1;
  int x = 5;
  x <<= 2; x >>= 1; x ^= 3; x &= 15; x |= 16; x %= 7; x -= 1;
  int y = -x;
  int z = ~y;
  /* ++x + x-- would modify x twice, unsequenced (C17 6.5p2) */
  int pre = ++x;
  pre += x--;
  return (u == 205032704u) + (w == 1048581ul) + (sll == -3) + (sh == 900) + (sc == -56)
    + b + r + (c == 2) + (ch == 'b') + (x == 4) + (y == -4) + (z == 3) + (pre == 10)
    + (low(0x1234) == 0x34) + (sizeof(long) >= 4);
}
