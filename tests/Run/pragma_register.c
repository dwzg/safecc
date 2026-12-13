/* The _Pragma operator (C17 6.10.9), also from the replacement of a
   macro, and #pragma (6.10.6): none changes the program. Objects
   declared with register (6.7.1p6): everything but their address. */
#define DO_PRAGMA(x) _Pragma(#x)
#pragma STDC FP_CONTRACT OFF
DO_PRAGMA(STDC CX_LIMITED_RANGE OFF)
_Pragma("a pragma that nobody knows") static int f(register int a, register const char *s) {
  register int i, n = 0;
  for (i = 0; s[i]; i++) n += s[i] - '0' + a;
  return n;
}
struct s { int a, b; };
static int g(v, w) register struct s v; register long w; { v.a += (int)w; return v.a * v.b; }

int main(void) {
  _Pragma("STDC FENV_ACCESS OFF")
  register int r = 3;
  register struct s v = { 4, 5 };
#pragma once
  r += (int)sizeof r + (int)_Alignof(int);      /* 11 */
  return f(r, "12") + g(v, 2L) + v.b;          /* 25 + 30 + 5 */
}
