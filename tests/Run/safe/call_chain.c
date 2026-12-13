/* Calls inside calls, and blocks inside blocks: the program has a bound
   on its memory (docs/planning/07-safe-profile.md). The objects of a block
   and the parameters of a call last until the block is left or the call
   returns (C17 6.2.4p6, 6.9.1p10), so the bound is the most that is live
   at once: the deepest chain of calls and blocks, not their sum. */
struct acc { int n; long sum; };

static int leaf(int x) { int t[4] = {x, x + 1, x + 2, x + 3}; return t[x & 3]; }

static int mid(int x, int y) {
  int r = 0;
  { int a[8] = {0}; a[x & 7] = leaf(x); r += a[x & 7]; }
  { int b[16] = {0}; b[y & 15] = leaf(y) + leaf(x); r += b[y & 15]; }
  return r;
}

static struct acc step(struct acc a, int v) {
  a.n++;
  a.sum += mid(v, a.n);
  return a;
}

static int top(int n) {
  struct acc a = {0, 0};
  for (int i = 0; i < n; i++) {
    int w = i * 3;
    a = step(a, w);
    if (i == 5) { int skip[2] = {1, 2}; a.sum += skip[1]; continue; }
    switch (i & 3) {
      case 0: { int u = leaf(i); a.sum += u; break; }
      case 1: a.sum += mid(i, i);
      default: a.sum -= 1;
    }
  }
  return (int)(a.sum & 63) + a.n;
}

int main(void) { return top(9) + mid(1, 2); }
