/* C17 6.7.6p6: a declarator in parentheses declares what the one without them does, however many
   there are. The parameter type list next to the identifier is that of the function (6.9.1p2),
   and its scope goes on in the body (6.2.1p4). */
typedef int T;

static int (((f)))(int a) { return a + 1; }
static int ((((g))))(int T) { return T * 2; }
static int (((((h)))))(a, b) int a; char b; { return a - b; }
static int (*(((k)))(int T))(int) { return T ? f : ((((g)))); }
static int (((n)))(void) { T t = 3; return t; }
static int *(((p)))(int *(((q)))) { return (((q))) + 1; }

int main(void) {
  int (((proto)))(int);
  int a[2] = {4, 5};
  int (*(((ptr))))(int) = f;
  if ((((f)))(6) != 7) return 1;
  if (g(6) != 12) return 2;
  if (h(9, 2) != 7) return 3;
  if (k(1)(1) != 2 || k(0)(5) != 10) return 4;
  if (n() != 3) return 5;
  if (*p(a) != 5) return 6;
  if (ptr(1) != 2) return 7;
  return proto(3) - 9;
}

int (((proto)))(int T) { return T * 3; }
