/* An object with bit-fields in a block that a switch or a goto enters past its
   declaration (C17 6.8.4.2p7, 6.2.4p6): its value is indeterminate, as it is
   where the declaration is reached. */
struct reg { unsigned en : 1, div : 7; int trim : 5; };
static int jump(int k) {
  int r = 0;
  switch (k) {
    struct reg s;
  case 0: s.div = 3; s.div++; r = s.div; break;
  case 1: { struct reg t; t.trim = 4; t.trim--; r = t.trim + 10; } break;
  default: goto in;
  }
  return r;
  { struct reg v[2];
in: v[1].div = 9; v[1].div += k; v[0] = v[1]; r = v[0].div; }
  return r;
}
int main(void) { return jump(0) != 4 || jump(1) != 13 || jump(5) != 14; }
