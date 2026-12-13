/* Arithmetic at the edges of where it is defined (C17 6.5p5, 6.5.5p6,
   6.5.7p3, 6.5.7p4): every operation here has a representable result, so a
   run-time check must let it pass. The operands are objects, so that no
   compiler folds the operations. */
int imax = 2147483647, imin = -2147483647 - 1;
long long lmax = 9223372036854775807LL, lmin = -9223372036854775807LL - 1;
unsigned umax = 4294967295u;
short smin = -32768;
signed char cmax = 127;
int one = 1, m1 = -1, zero = 0, n30 = 30, n31 = 31, n62 = 62, n63 = 63;
int root = 46340;
long long lroot = 3037000499LL;

int main(void) {
  int r = 0;
  r += imax + zero == imax;
  r += imax - one + one == imax;
  r += imin + imax == -1;
  r += imin - zero == imin;
  r += imin + one - one == imin;
  r += -imax == imin + 1;
  r += imin / one == imin;
  r += imax / m1 == -imax;
  r += imax % m1 == 0;
  r += imax * one == imax;
  r += imin * one == imin;
  r += imax * m1 == imin + 1;
  r += root * root == 2147395600;
  r += one << n30 == 1073741824;
  r += imax >> n31 == 0;
  r += umax + one == 0;
  r += umax * umax == 1u;
  r += umax << n31 == 2147483648u;
  r += 0u - one == umax;
  r += umax / umax == 1;
  r += lmax + zero == lmax;
  r += lmin + lmax == -1;
  r += -lmax == lmin + 1;
  r += lmin / one == lmin;
  r += lmax / m1 == -lmax;
  r += lroot * lroot == 9223372030926249001LL;
  r += 1LL << n62 == 4611686018427387904LL;
  r += lmax >> n63 == 0;
  short s = smin;
  s += 1;
  s -= 1;
  r += s == smin;
  signed char c = cmax;
  c -= 127;
  c -= 127;
  c -= 1;
  r += c == -128;
  int x = imax;
  x -= imax;
  x -= imax;
  r += x == -imax;
  x--;
  r += x == imin;
  x++;
  x /= m1;
  r += x == imax;
  x <<= zero;
  x >>= n30;
  r += x == 1;
  x <<= n30;
  r += x == 1073741824;
  long long y = lroot;
  y *= y;
  r += y == 9223372030926249001LL;
  y = lmin;
  y++;
  y = -y;
  r += y == lmax;
  return r;
}
