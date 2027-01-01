/* Functions that are defined with an empty list and used as values (C17 6.7.6.3p14, p15): the type of each has no
   prototype, unless another declaration in scope gives it one (6.2.7p3, p4). */
int one() { return 1; }
static int two() { return 2; }
struct ops { int (*get)(); int (*put)(void); };
static struct ops table = { one, &two };
typedef struct ops *(*chooser)();

struct ops *ops() { return &table; }
chooser choose() { return ops; }

/* the composite type of these has a prototype */
int three();
int three(void);
int three() { return 3; }
int four() { return 4; }
int four(void);

int apply(int (*f)(), int (*g)(void)) { return f() * 10 + g(); }

int main() {
  int (*p)() = one;
  int (*q)(void) = one;            /* compatible: no parameters, none of a promoted type */
  int r = p() + q() + (*two)();                                   /* 4 */
  r += (&one == p) + !(p == two);                                 /* 6 */
  r += choose()()->get() + choose()()->put();                     /* 9 */
  r += _Generic(one, int (*)(int): 1, default: 100);              /* 10: compatible with int () */
  r += _Generic(three, int (*)(int): 100, int (*)(void): 1);      /* 11 */
  r += _Generic(&four, int (*)(int): 100, int (*)(void): 1);      /* 12 */
  p = three;
  r += apply(four, p) - 40;                                       /* 15 */
  return r + (1 ? two : one)() + apply(one, one) + 14;            /* 42 */
}
