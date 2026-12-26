/* A bit-field as the controlling expression of a generic selection, and as the
   expression that is taken (C17 6.5.1.1). The standard does not say with which
   type name the type of a bit-field is compatible: here, as in gcc and clang, it is
   the declared type where the width is that of the type. So the program is outside
   the proved fragment, and in a file of its own. */
struct s { unsigned w : 32; unsigned f : 3; signed g : 4; };
int main(void) {
  struct s l = { 7, 5, -2 };
  int r = _Generic(l.w, unsigned: 1, int: 2, default: 3) == 1;
  /* the value is that of the bit-field, promoted (6.3.1.1p2) */
  r += _Generic(1, int: l.f, default: 0) == 5;
  r += _Generic(1, default: l.g) - 1 < 0;
  return r;   /* 3 */
}
