/* Volatile objects of type long double (C17 6.7.3p7) through left operands with
   side effects, which are evaluated once (6.5.2.4p2, 6.5.16.2p3, 6.5.16p3), and
   the postfix operators, whose value is the one before. The exit status is the
   number of right results, 42 with the constant at the end. */
static volatile long double a[4] = {1, 2, 3, 4};
static volatile int n = 3;
static int calls;
static volatile long double *at(int i) { calls++; return &a[i]; }

int main(void) {
  int r = 0, i = 0;
  volatile long double l = 7;
  volatile long double *p = a;
  r += l++ == 7 && l == 8;
  r += l-- == 8 && l == 7;
  r += *p++ == 1 && p == &a[1];
  *p++ = 8; r += a[1] == 8 && p == &a[2];
  *--p += 3; r += a[1] == 11 && p == &a[1];
  a[i++] = 5; r += a[0] == 5 && i == 1;
  a[i++] *= 2; r += a[1] == 22 && i == 2;
  *at(2) = 6; r += a[2] == 6 && calls == 1;
  *at(2) /= 4; r += a[2] == 1.5L && calls == 2;
  r += *at(3) == 4 && calls == 3;
  r += (*at(3))++ == 4 && a[3] == 5 && calls == 4;
  a[n] = n; r += a[3] == 3;
  { const volatile long double c = l; r += c == 7; }
  return r + 29;
}
