/* Bit-fields of structure values that are no lvalues (C17 6.5.2.3p3, 6.2.4p8):
   of the value of a call, of an assignment, and of ?: and a comma over them.
   The call is evaluated once, where it stands. */
struct ctrl { unsigned osrs_t : 3, osrs_p : 3, mode : 2; int wide : 20; signed char s : 5; _Bool on : 1; unsigned top : 32; };
typedef struct { int a : 9; int b; } pair;
struct out { char pad; union { struct ctrl c; unsigned char raw[16]; } u; };
static int calls;
static struct ctrl unpack(unsigned char v) {
  struct ctrl c = { v >> 5, (v >> 2) & 7, v & 3, -((int)v * 1000), (signed char)(v % 16 - 16), v != 0, 4000000000u + v };
  calls++;
  return c;
}
static pair mk(int x) { pair p = { x, x + 1 }; calls++; return p; }
static struct out nest(void) { struct out o = { 1, { { 5, 6, 3, -7, -16, 1, 9 } } }; return o; }
int main(void) {
  struct ctrl a = unpack(0x57), b = { 0 };
  int i = 1, r = 0;
  if (unpack(0x57).mode != 3 || unpack(0x57).osrs_p != 5 || unpack(0x57).osrs_t != 2) return 1;
  if (calls != 4) return 2;
  if (unpack(0x57).wide != -87000 || unpack(0x57).s != -9 || !unpack(1).on || unpack(0).on) return 3;
  if (unpack(3).top != 4000000003u || (unpack(3).top > 0) != 1 || unpack(3).osrs_t - 1 >= 0) return 4;
  if ((b = a).wide != -87000 || (b = a, b.mode = 1, b = b).mode != 1) return 5;
  if ((i ? unpack(2) : unpack(1)).mode != 2 || (i--, unpack(3)).mode != 3 || (i ? (b = a) : unpack(1)).mode != 1) return 6;
  if (calls != 14) return 7;
  if (mk(-200).a + mk(7).a * mk(8).b != -137) return 8;
  while (mk(i).a < 5) i += mk(2).a;
  if (nest().u.c.wide != -7 || nest().u.c.s != -16 || nest().u.c.osrs_p != 6) return 9;
  switch (unpack(0x41).mode) { case 1: r = 5; }
  if (sizeof(unpack(1).mode + 0) != sizeof(int) || sizeof(nest().u) != 16) return 10;
  return i + r - 11;
}
