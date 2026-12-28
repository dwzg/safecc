/* C17 6.5.2.2p6: without a prototype an argument of a signed integer type is
   right for a parameter of the corresponding unsigned one, and the other way,
   if both types have the value */
static int calls;
int low(u) unsigned u; { calls++; return (int)(u & 15); }
long wide(n) long n; { return n / 2; }
int neg(n) int n; { return n < 0; }
static int byte(b) unsigned char b; { return b; }
int count(n) unsigned long n; { return n == sizeof(int) ? 1 : 0; }
int main(void) {
  int i = 0, big = 2147483647;
  unsigned u = 2147483647u;
  int r = low(3) + low(i++ + 9);                  /* 3 + 9 */
  if (low(big) != 15 || low('0') != 0 || calls != 4) return 1;
  if (wide(80ul) != 40 || neg(u) || neg(0u)) return 2;
  if (byte(300u) != 44 || !count(4l)) return 3;
  return r + i + 20;
}
