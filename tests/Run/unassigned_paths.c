/* C17 6.2.4p6, 6.3.2.1p2: objects of automatic storage duration that are
   assigned on some paths and read on others, which the program does not
   take without the assignment. Such an object may be in a register that
   holds anything at the function's entry, a structure of the caller
   included. */
struct pair { long a; int b; };
union word { unsigned u; unsigned char c[4]; };

static struct pair twice(struct pair p) { p.a *= 2; p.b *= 2; return p; }

/* a pointer, assigned in the first iteration */
static int loop(void) {
  int *p;
  int i = 0;
  while (i < 2) {
    if (i == 5) return *p;
    p = &i;
    i++;
  }
  return *p;
}

/* integers and pointers that live across calls, so in saved registers */
static long calls(int n, struct pair s) {
  long x, y;
  struct pair *p, *q;
  int set = 0;
  for (int i = 0; i < n; i++) {
    if (i == 1) { x = s.a; p = &s; set = 1; }
    s = twice(s);
    if (set) { y = x + p->b; q = p; s = twice(*q); }
  }
  return set ? x + y + q->a : s.a;
}

/* more of them than there are registers */
static int many(int n) {
  int a, b, c, d, e, f, g, h, i, j, k, l, m, o, *p, *q;
  if (n > 0) { a = n; b = a + 1; c = b + 1; d = c + 1; e = d + 1; f = e + 1; g = f + 1; }
  if (n > 1) { h = g + 1; i = h + 1; j = i + 1; k = j + 1; l = k + 1; m = l + 1; o = m + 1; }
  if (n > 2) { p = &a; q = p; }
  if (n > 2) loop();
  if (n > 2) return *p + *q + b + c + d + e + f + g + h + i + j + k + l + m + o;
  if (n > 1) return a + h + o;
  return n > 0 ? a + g : 0;
}

/* jumps into and out of the block of the object */
static int jumps(int n) {
  int t = 0;
  union word w, *p;
again:
  switch (n) {
    int x;
    struct pair s;
  case 0: x = 5; s.a = x; s.b = 1; t += x + (int)twice(s).a; break;
  case 1: x = 6; t += x; n = 0; goto again;
  case 2: w.u = 0; w.c[0] = 3; p = &w; n = 1; goto again;
  default: return -1;
  }
  if (t > 25) return t;
  return t + (n ? p->c[0] : 0);
}

int main(void) {
  struct pair s = {1, 2};
  if (loop() != 2) return 1;
  if (calls(3, s) != 2 + 34 + 32 || calls(1, s) != 2) return 2;
  if (many(0) != 0 || many(1) != 8 || many(2) != 2 + 9 + 15) return 3;
  if (many(3) != 3 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15 + 16) return 4;
  if (jumps(0) != 15 || jumps(1) != 21 || jumps(2) != 21 || jumps(3) != -1) return 5;
  return 0;
}
