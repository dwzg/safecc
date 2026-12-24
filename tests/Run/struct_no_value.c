/* C17 6.9.1p12: a function whose type is a structure or union type may end
   without a value if the caller does not use it. */
struct pair { int a, b; };
struct big { long v[12]; char c; };
union either { int i; short s[5]; };
enum shape { DOT, LINE };

static int n;

/* every value of the enumeration returns, but the end is reachable for all
   the compiler can see */
static struct pair size(enum shape s) {
  switch (s) {
  case DOT: return (struct pair){1, 1};
  case LINE: return (struct pair){7, 1};
  }
}

static struct big fill(int c) {
  struct big b = {{c}, 2};
  n++;
  if (c > 1) return b;
}

static union either pick(int c) {
  union either e;
  e.i = c;
  n++;
  if (c) return e;
}

/* no end is reachable here */
static struct pair forever(int c) {
  while (1) {
    if (c++ > 3) return (struct pair){c, n};
  }
}

int main(void) {
  struct big b = {{40}, 1};
  fill(0);
  (void)fill(1);
  pick(0);
  if (n > 0) fill(0); else fill(1);
  for (int i = 0; i < 2; i++, pick(0)) b.v[1] += i;
  if (n != 6) return 1;
  b = fill(9);
  if (b.v[0] != 9 || b.v[1] != 0 || b.c != 2) return 2;
  if (pick(5).i != 5 || n != 8) return 3;
  if (size(DOT).a + size(LINE).a != 8) return 4;
  if (forever(0).a != 5 || forever(9).b != 8) return 5;
  return 0;
}
