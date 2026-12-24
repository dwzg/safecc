/* C17 6.9.1p12, 6.8.3p2, 6.5.15p4, 6.5.17p2: functions that end without a
   value, called in operands of ?: and of the comma operator whose value
   nothing uses. */
struct pair { int a, b; };
union either { int i; short s[5]; };

static int n;
static struct pair one = {1, 2};

static int i(int c) { n++; if (c > 1) return c; }
static unsigned long ul(int c) { n++; if (c > 1) return c; }
static double d(int c) { n++; if (c > 1) return c; }
static int *p(int c) { n++; if (c > 1) return &n; }
static void *v(int c) { n++; if (c > 1) return &n; }
static struct pair s(int c) { n++; if (c > 1) return one; }
static union either u(int c) { union either e = {c}; n++; if (c > 1) return e; }
static void none(void) { n++; }

int main(void) {
  /* the operands of ?:, of each type */
  n ? i(0) : i(1);
  n ? ul(0) : ul(1);
  n ? d(0) : d(1);
  n ? p(0) : p(1);
  n ? v(0) : (void *)0;
  n ? s(0) : s(1);
  n ? u(0) : u(1);
  if (n != 7) return 1;

  /* an operand that is an object, and one with a value */
  n ? s(0) : one;
  n > 100 ? one : s(1);
  n ? s(2) : s(0);
  if (n != 10) return 2;

  /* the comma operator, and one in the other */
  i(0), s(1);
  (s(0), n ? i(0) : i(1)), u(0);
  n ? (s(0), s(1)) : one;
  n ? (n > 100 ? i(0) : i(1)) : n;
  if (n != 18) return 3;

  /* the other places where an expression is evaluated for its effects */
  (void)(n ? s(0) : s(1));
  for (n ? p(0) : p(1); n < 24; n & 1 ? s(0) : s(1)) none();
  if (n != 24) return 4;

  /* a value that is used is there */
  struct pair r = n ? s(2) : s(0);
  if (r.a != 1 || r.b != 2 || (n ? i(7) : i(0)) != 7) return 5;
  return (s(0), n) - 27;
}
