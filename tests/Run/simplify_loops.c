/* What passes 4b and 4c know where paths join, in loops and after
   branches, and results that are written straight to a variable. */
static long long far(int c, int i) {
  long long x;
  if (c) x = 1ll << 40; else x = i;        /* fits an int on one path only */
  return x == (int)x;
}
static int narrow(int c, int v) {
  int x;
  if (c) x = 300; else x = (signed char)v;
  return (signed char)x;
}
static unsigned wrap(int n) {
  unsigned char b = 250; unsigned short h = 65530; unsigned u = 4294967290u; int r = 0;
  for (int i = 0; i < n; i++) { b++; h++; u++; r += (b == 0) + 2 * (h == 0) + 4 * (u == 0); }
  return (unsigned)r;
}
static int swaps(int n) {
  int a = 1, b = 2, c = 3;
  for (int i = 0; i < n; i++) { int t = a; a = b; b = c; c = t; }
  return a * 100 + b * 10 + c;
}
static int chained(int p) {
  int a, b, c;
  a = b = c = p + 1;                       /* the value is needed after the copy */
  b = a++ + c; c = (a = b); a--;
  return a * 100 + b * 10 + c;
}
static int twice(int n) { return 2 * n; }
static int calls(int n) {
  int x = 1, y;
  while (n-- > 0) { y = twice(x); x = y + 1; y = n; }
  return x;
}
static int select(int n) {
  int s = 0, m;
  for (int i = 0; i < n; i++) { m = i % 3 == 0 ? i : i % 3 == 1 ? -i : 7; s += m; }
  return s;
}
static int walk(const int *p, const int *e) {
  int s = 0; const int *q = p;
  while (p != e) { s = s * 3 + *p++; if (s & 1) q = p; }
  return s * 10 + (int)(e - q);
}
static int back(int n) {
  int i = 0, s = 0;
again:
  s += i; i = i + 1;
  if (i < n) goto again;
  return s;
}

int main(void) {
  int a[4] = {1, 2, 3, 5};
  if (far(1, 5) != 0 || far(0, -5) != 1) return 1;
  if (narrow(1, 0) != 44 || narrow(0, 200) != -56) return 2;
  if (wrap(10) != 7 || wrap(3) != 0 || wrap(262) != 8) return 3;
  if (swaps(4) != 231) return 4;
  if (chained(1) != 344) return 5;
  if (calls(4) != 31) return 6;
  if (select(8) != 9 - 12 + 14) return 7;
  if (walk(a, a + 4) != 590) return 8;
  if (back(5) != 10) return 9;
  return 6;
}
