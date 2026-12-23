/* A designated initializer for a member of a structure that an initializer
   before it gave a value as a whole (C17 6.7.9p19): the other members keep that
   value, "because implicit initialization does not override explicit
   initialization" (WG14, defect report 413). gcc 14 sets them to zero and
   gives 8; clang gives 24. */
struct p { int x, y; };
int main(void) {
  struct p o = {1, 2};
  struct { struct p p; int t; } e = {.p = o, .p.y = 8, 9};
  return e.p.x * 16 + e.p.y - 24;
}
