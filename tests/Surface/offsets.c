/* offsetof in expressions that are evaluated (C17 7.19p3): the member
   designator may name an element of an array, although no pointer to an object
   is moved there. */
#include <stddef.h>
struct pt { char t; short v[3]; };
struct rec { char k; struct pt in[4]; union { long l; char b[8]; } u; struct { int x, y[2]; } s[2]; };
enum { I = 2 };
static size_t at = offsetof(struct rec, in[I].v[1]);
static const size_t tab[] = { offsetof(struct rec, in), offsetof(struct rec, in[1]), offsetof(struct rec, in[3].t) };
static size_t field(int n) {
  size_t r = offsetof(struct rec, in[1]);
  if (n > 2) r += offsetof(struct rec, s[1].y[1]) - offsetof(struct rec, s);
  return n == 0 ? offsetof(struct pt, v[2]) : r;
}
static short get(const struct rec *r) { return *(const short *)((const char *)r + offsetof(struct rec, in[2].v[1])); }
int main(void) {
  struct rec r = { 0 };
  r.in[2].v[1] = 77;
  if (get(&r) != 77) return 1;
  if ((size_t)((char *)&r.in[2].v[1] - (char *)&r) != at) return 2;
  if (tab[1] - tab[0] != sizeof(struct pt) || tab[2] - tab[0] != 3 * sizeof(struct pt)) return 3;
  if (field(0) != 6 || field(1) != tab[1] || field(3) - field(1) != sizeof r.s[0] + 8) return 4;
  if (offsetof(struct rec, u.b[7]) - offsetof(struct rec, u) != 7) return 5;
  int i = 0;
  if ((i++, offsetof(struct rec, in[I])) != tab[0] + 2 * sizeof(struct pt) || i != 1) return 6;
  if (!offsetof(struct rec, in[1]) || (int)offsetof(struct pt, v[1]) != 4) return 7;
  return 0;
}
