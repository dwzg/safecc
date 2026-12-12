/* Statements (C17 6.8): selection, iteration and jumps, with labels and
   jumps into and out of blocks (6.8.6.1, 6.2.4p6). */
static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

static int classify(int c) {
  switch (c) {
  case 0: return 100;
  case 1:
  case 2: c += 10;            /* falls through */
  case 3: c *= 2; break;
  default: c = -c;
  case -1: c--; break;
  case 'a': { int t = c; c = t + 1; }
  }
  return c;
}

/* a loop entered in its middle through a switch */
static int copy(char *to, const char *from, int count) {
  int n = (count + 3) / 4, steps = 0;
  if (count <= 0) return 0;
  switch (count % 4) {
  case 0: do { *to++ = *from++; steps++;
  case 3:      *to++ = *from++; steps++;
  case 2:      *to++ = *from++; steps++;
  case 1:      *to++ = *from++; steps++;
          } while (--n > 0);
  }
  return steps;
}

static int collatz(unsigned n) {
  int steps = 0;
  while (n != 1) { if (n % 2) n = 3 * n + 1; else n /= 2; steps++; }
  return steps;
}

static int search(int grid[4][4], int want) {
  int found = -1;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      if (grid[i][j] == want) { found = i * 4 + j; goto done; }
done:
  return found;
}

static int jumps(int n) {
  int r = 0;
  goto middle;
  {
    int x;                      /* its lifetime starts when the block is entered by the jump */
  again:
    x = n * 2;
    r += x;
    n--;
  middle:
    if (n > 0) goto again;
  }
  return r;
}

static int nested(void) {
  int total = 0;
  for (int i = 0; i < 6; i++) {
    if (i == 1) continue;
    int j = 0;
    while (1) {
      if (j > i) break;
      switch (j) {
      case 2: j++; continue;    /* continues the while loop */
      case 4: goto next;
      }
      total += i * j;
      j++;
    }
  next:;
  }
  return total;
}

int main(void) {
  for (int c = -2; c <= 5; c++) mix(classify(c));
  mix(classify('a'));
  char buf[16] = {0};
  for (int n = 0; n <= 9; n++) { mix(copy(buf, "abcdefghi", n)); mix(buf[n ? n - 1 : 0]); }
  mix(collatz(27)); mix(collatz(1));
  int grid[4][4];
  for (int i = 0; i < 16; i++) grid[i / 4][i % 4] = i * i % 17;
  mix(search(grid, 13)); mix(search(grid, 3)); mix(search(grid, 0));
  mix(jumps(4)); mix(jumps(0)); mix(nested());
  int i = 0, s = 0;
  do { s += i; i += 3; } while (i < 20);
  mix(s);
  for (i = 10; i; i--) ;
  mix(i);
  for (;;) { if (++i == 5) break; }
  mix(i);
  if (i) if (i == 6) s = 1; else s = 2;      /* else belongs to the inner if */
  mix(s);
  { int i = 100; s += i; }                   /* a block with its own i */
  mix(s + i);
  return h % 251;
}
