/* Volatile bit-fields, whose units are loaded and stored as wholes (C17 6.7.3p7): what lies
   beside them stays (3.14p3, 6.2.6.1p7). An object that is not initialized, with
   padding in the unit; other members at the edge of a unit, a flexible array
   member too, that the right operand changes; `: 0`; a union; 64 bits; a structure in
   which nothing is volatile, through a pointer to a volatile one. */
struct pad { volatile unsigned a : 3; unsigned b : 5; };
struct edge { volatile unsigned a : 3; char c; volatile unsigned d : 6; short s; };
struct flex { volatile unsigned a : 8; char d[]; };
struct zero { volatile unsigned a : 4; char : 0; unsigned b : 4; int : 0; volatile unsigned c : 4; };
union un { volatile unsigned a : 6; unsigned char b[8]; unsigned long long all; };
struct wide { unsigned x : 5; volatile long long v : 40; unsigned long long y : 15; };
struct plain { unsigned en : 1, mode : 3; int count : 12; };
struct outer { char head; struct pad p; char tail; };
static union { struct flex f; unsigned char room[8]; } fl;
static struct edge e;
static struct zero z;
static int fe(void) { e.c = 77; e.s = -5; return 9; }
static int ff(void) { fl.f.d[0] = 11; fl.f.d[2] = 13; return 0x155; }
static int fz(void) { z.b = 9; z.c = 6; return 3; }
static void set(volatile struct plain *p, int m) { p->mode = m; p->count -= 3; p->en ^= 1; }
static struct pad copy(struct pad p) { struct pad q; q = p; q.a++; return q; }
int main(void) {
  struct pad p;                       /* not initialized */
  p.a = 5; p.b = 17;
  struct pad r = copy(p);
  if (r.a != 6 || r.b != 17 || p.a != 5) return 1;
  e.a = fe(); e.d = fe() + 60;        /* 1; 69 is 5 in six bits */
  if (e.a != 1 || e.d != 5 || e.c != 77 || e.s != -5) return 2;
  fl.f.a = ff();
  if (fl.f.a != 0x55 || fl.f.d[0] != 11 || fl.f.d[1] != 0 || fl.f.d[2] != 13) return 3;
  z.a = fz(); z.c += 4;
  if (z.a != 3 || z.b != 9 || z.c != 10) return 4;
  union un u; u.all = 0x1122334455667788; u.a = 0x15; u.a |= 0x22;
  if (u.a != 0x37 || u.all != 0x11223344556677b7) return 5;
  struct wide w = { 21, -7, 12345 };
  long long old = w.v++; w.v *= 1000000007LL; w.v -= (w.x = 3, 1);
  if (old != -7 || w.v != -6000000043LL || w.x != 3 || w.y != 12345) return 6;
  struct plain l; l.en = 1; l.mode = 0; l.count = 2;
  set(&l, 6);
  if (l.en != 0 || l.mode != 6 || l.count != -1) return 7;
  struct outer o, t[2]; o.head = 'h'; o.tail = 't'; o.p.a = 2; o.p.b = 3; t[1] = o; t[1].p.a = 7;
  if (t[1].head != 'h' || t[1].tail != 't' || t[1].p.a != 7 || t[1].p.b != 3 || o.p.a != 2) return 8;
  return 83;
}
