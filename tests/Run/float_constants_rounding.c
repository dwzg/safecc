/* The value of a decimal floating constant is the nearest value of its type
   (C17 6.4.4.2p3, F.5), here that of the hexadecimal constant beside it. The
   exact value of each lies between two values of the type, just above the
   middle or, in the last group, at the middle or just beside it: a compiler
   that cuts off the digits it does not keep, without noting that there were
   any, takes the first for the middle and rounds them to even, down.
   The program returns the number of constants that have the right value. */
int main(void) {
  int n = 0;
  n += 1e-5 == 0x1.4f8b588e368f1p-17;
  n += 2e-5 == 0x1.4f8b588e368f1p-16;
  n += 1e-17 == 0x1.70ef54646d497p-57;
  n += 41e-24 == 0x1.8c87154dff6c7p-75;
  n += 9e-34 == 0x1.2b138855ab5d3p-110;
  n += 281e-34 == 0x1.23ce9d055d6bdp-105;
  n += 3e-40 == 0x1.a22393b33036bp-132;
  n += 21e-42 == 0x1.d450ce624a7abp-136;
  n += 5e-64 == 0x1.a53fc9631d10dp-211;
  n += 1e-18f == 0x1.2725dep-60f;
  n += 1e-22f == 0x1.e39202p-74f;
  n += 25e-24f == 0x1.e39202p-76f;
  /* 2^53 + 1 is in the middle of 2^53 and 2^53 + 2; to even, down */
  n += 9007199254740993.0 == 0x1p53;
  n += 9007199254740993.000000000000000000001 == 0x1.0000000000001p53;
  n += 9007199254740992.999999999999999999999 == 0x1p53;
  /* 2^53 + 3 is in the middle of 2^53 + 2 and 2^53 + 4; to even, up */
  n += 9007199254740995.0 == 0x1.0000000000002p53;
  n += 16777217.0f == 0x1p24f;
  n += 16777217.0000000000000000001f == 0x1.000002p24f;
  return n;
}
