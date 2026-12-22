/* Alignment specifiers of members (C17 6.7.5): with a type name and with a
   constant expression, several of them, _Alignas(0), before and after
   `const`; members after padding, after bit-fields, in unions, anonymous
   ones, a flexible array member; the size and alignment of the types. */
#include <stdalign.h>
#include <stddef.h>
enum { A = 8 };
typedef struct block { size_t size; alignas(max_align_t) struct block *next; char tag; } block_t;
struct s { char c; _Alignas(A) char d; char e; alignas(int) const char f; };
struct t { _Alignas(16) int x; char y; };
struct b { unsigned p : 3; unsigned q : 7; const _Alignas(4) alignas(short) char r; unsigned v : 5; _Alignas(8) short w[2]; };
union u { _Alignas(8) char c; short s; };
struct w { char a; alignas(4) struct { char p, q; }; char z; };
struct f { char n; _Alignas(8) unsigned char data[]; };
struct z { char a; _Alignas(0) short b; _Alignas(0) _Alignas(2) char c; };
static block_t pool[2];
static int off(const void *base, const void *m) { return (int)((const char *)m - (const char *)base); }
int main(void) {
  struct s s = { 1, 2, 3, 4 };
  struct s s2[2] = { { .d = 5 }, { .f = 6, .c = 7 } };
  struct t t = { 100, 2 };
  struct b b = { 5, 99, 7, 21, { -3, 300 } };
  union u u = { 9 };
  struct w w = { 1, { 2, 3 }, 4 };
  struct z z = { 1, 2, 3 };
  _Bool ok = 1;
  pool[0].next = &pool[1]; pool[1].size = 17; pool[1].tag = 3;
  ok = ok && _Alignof(block_t) == alignof(max_align_t) && off(pool, &pool[0].next) == (int)alignof(max_align_t) && pool[0].next->size == 17;
  ok = ok && sizeof(struct s) == 16 && alignof(struct s) == 8 && off(&s, &s.d) == 8 && off(&s, &s.e) == 9 && off(&s, &s.f) == 12;
  ok = ok && sizeof(struct t) == 16 && alignof(struct t) == 16 && off(&t, &t.y) == 4;
  ok = ok && sizeof(struct b) == 16 && off(&b, &b.r) == 4 && off(&b, b.w) == 8;
  ok = ok && sizeof(union u) == 8 && alignof(union u) == 8 && sizeof(struct w) == 8 && off(&w, &w.q) == 5 && off(&w, &w.z) == 6;
  ok = ok && sizeof(struct f) == 8 && alignof(struct f) == 8 && sizeof(struct z) == 6 && off(&z, &z.b) == 2;
  struct s c = s2[1]; c.d = 8;
  b.q++; b.v -= 1; u.s = 300;
  ok = ok && b.p == 5 && b.r == 7 && b.w[0] == -3;
  if (!ok) return 1;
  return s.c + s.d + s.e + s.f + s2[0].d + c.f + c.c + c.d + c.e + t.x % 7 + t.y + b.q + b.v
    + (u.s == 300) + w.a + w.p + w.q + w.z + z.b + z.c;
}
