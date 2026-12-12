/* Expressions (C17 6.5): every production of A.2.1 the parser accepts. */
struct point { int x, y; };
struct line { struct point a, b; };
int f(int a, int b);
int (*table[4])(int, int);
int g(void) {
  int a = 1, b = 2, c = 3;
  int v[8] = { 0 };
  int *p = v, **pp = &p;
  struct line l = { { 1, 2 }, { 3, 4 } }, *lp = &l;
  /* primary and postfix */
  a = (b);
  a = v[1] + p[b] + 2[v];
  a = f(a, b) + table[0](1, 2) + (*table[1])(a, b);
  a = l.a.x + lp->b.y + (&l)->a.y + (*lp).b.x;
  a++; b--; p++;
  a = ((struct point){ 1, 2 }).x + (struct point){ .y = 3, }.y;
  /* unary */
  ++a; --b;
  a = -b + +c - ~a + !b;
  a = *p + **pp + *&a;
  a = sizeof a + sizeof(int) + sizeof(struct line) + sizeof v / sizeof v[0] + sizeof(a) + sizeof (a) + 1;
  a = _Alignof(long) + sizeof (int){ 0 } + sizeof(int[3]);
  /* casts */
  a = (int)b + (unsigned char)c + (long)(a) - (int)-b + (int)*p + (int)sizeof(char);
  p = (int *)(void *)v;
  /* binary operators, by level */
  a = a * b / c % 7;
  a = a + b - c;
  a = a << 2 >> 1;
  a = a < b, a = a > b, a = a <= b, a = a >= b;
  a = a == b != c;
  a = a & b ^ c | a;
  a = a && b || c && !a;
  a = a + b * c - (a + b) * c;
  a = a - b - c;          /* left associative */
  a = a < b == b < c;
  a = a | b & c;
  /* conditional and assignment */
  a = a ? b : c ? a : b;
  a = a ? b, c : a;
  a = b = c;
  a += 1; a -= 1; a *= 2; a /= 2; a %= 3; a <<= 1; a >>= 1; a &= 7; a ^= 1; a |= 8;
  *p = v[2] = a;
  /* constants and string literals */
  a = 'a' + '\n' + 0x10 + 010 + 10u + 10l + 10ul + 10ll + 10ull;
  const char *s = "abc" "def";
  a = s[0] + "xyz"[1] + sizeof "abc";
  return a, b, c;
}
