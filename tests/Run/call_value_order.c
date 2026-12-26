/* The value of a call of which an array element is read is that of this evaluation of
   the call (C17 6.2.4p8, 6.5.2.2p5): in loops, after a jump past the place, in a
   recursive function, in nested calls, and with two calls in one expression. */
struct s { int n, a[4]; };
static int calls;
static struct s mk(int n) { struct s r = { n, { n, n + 1, n + 2, n + 3 } }; calls++; return r; }
static int depth(int n) { return n ? mk(depth(n - 1)).a[1] + mk(n).a[0] - n : 1; }
static int jump(int n) {
  int r = 0;
  goto in;
again:
  { r += 100; in: r += mk(n).a[n & 3]; }
  if (n-- > 0) goto again;
  return r;
}
static int pick(int c) {
  switch (c) {
    int r;
  case 1: r = mk(10).a[2]; if (r != 12) return -1; /* fall through */
  case 2: return mk(20).a[3];
  default: return mk(c).a[0];
  }
}
int main(void) {
  int r = 0, i;
  for (i = 0; mk(i).a[1] < 4; i++) r += mk(i).a[i] * 10;     /* (0 + 2 + 4) * 10 */
  if (r != 60 || calls != 7) return 1;
  for (i = 3; i--; ) { if (mk(i).a[0] == 1) continue; r += mk(i * i).a[3]; }   /* 7 + 3 */
  if (r != 70) return 2;
  if (mk(mk(mk(1).a[3]).a[2]).a[1] != 7) return 3;           /* 4, 6, 7 */
  if (mk(1).a[0] * 100 + mk(2).a[1] * 10 + mk(3).a[2] != 135) return 4;
  if (depth(4) != 5) return 5;
  if (jump(2) != 4 + 100 + 2 + 100 + 0) return 6;
  if (pick(1) != 23 || pick(2) != 23 || pick(7) != 7) return 7;
  do r--; while (mk(r).a[1] > 66);                           /* until r + 1 is 66 */
  return r;                                                  /* 65 */
}
