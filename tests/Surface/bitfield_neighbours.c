#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Two bit-fields are two objects, also where they share a byte, so unsequenced
   accesses to them are defined (C17 6.5p2, 6.5.16p3), in whichever order. `b`
   goes from the first byte into the second. */
struct s { unsigned a : 6, b : 6, c : 3, d : 17; } x;
struct v { volatile unsigned a : 6; unsigned b : 6; volatile unsigned c : 3; int e; } y;
static int set(int v) { x.b = v; return v / 2; }
int main(void) {
  int n = 0; struct s *p = &x; struct v *q = &y;
  x.a = x.b = 5; T(x.a == 5 && x.b == 5); T((x.a = 33) + (x.b = 42) == 75 && x.a == 33 && x.b == 42);
  T((x.b = 21) + x.a == 54 && x.b == 21); T(x.a++ + x.b++ == 54 && x.a == 34 && x.b == 22);
  T((x.b += 9) + (--x.a) == 64 && x.b == 31 && x.a == 33); T((p->c = 6) + p->b-- + x.a == 70 && x.c == 6 && x.b == 30);
  p->a ^= (x.b = 5); T(x.a == 36 && x.b == 5); x.a = set(40); T(x.a == 20 && x.b == 40 && x.c == 6 && x.d == 0);
  y.a = y.b = 7; T(y.a == 7 && y.b == 7); T((y.a = 60) + (y.c = 5) == 65 && y.a == 60 && y.c == 5 && y.b == 7);
  T(y.a + y.c == 65); T(y.a++ + q->b-- == 67 && y.a == 61 && y.b == 6); q->a ^= (y.b = 9); T(y.a == 52 && y.b == 9 && y.c == 5);
  return 0;
}
