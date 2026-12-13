/* A sort that exchanges elements through pointers to them: `&a[i]` is the
   address of an element, with a checked index (C17 6.5.3.2p3, 6.5.2.1p2).
   A counter is passed on through a chain of calls and a recursion. */
struct stats { long swaps; unsigned char seen[8]; };
static int tab[8] = {5, 3, 8, 1, 6, 2, 7, 4};
static long total;

static void exchange(int *a, int *b, struct stats *st) {
  int t = *a;
  *a = *b;
  *b = t;
  st->swaps++;
}

static int less(const int *a, const int *b) { return *a < *b; }

static void sort(struct stats *st) {
  for (int i = 0; i < 8; i++)
    for (int j = 0; j + 1 < 8 - i; j++)
      if (less(&tab[j + 1], &tab[j])) exchange(&tab[j], &tab[j + 1], st);
}

static void mark(struct stats *st, int v) { st->seen[v & 7] = 1; }

static void walk(struct stats *st, int i, long *sum) {
  if (i == 8) return;
  mark(st, tab[i]);
  *sum += tab[i];
  walk(st, i + 1, sum);
}

static void add(long *acc, const long *v) { *acc += *v; }

int main(void) {
  struct stats st = {0, {0}};
  long sum = 0;
  int ok = 1;
  sort(&st);
  walk(&st, 0, &sum);
  add(&total, &sum);
  add(&total, &st.swaps);
  for (int i = 0; i + 1 < 8; i++)
    if (tab[i] > tab[i + 1]) ok = 0;
  for (int i = 1; i < 8; i++)
    if (!st.seen[i]) ok = 0;
  return ok ? (int)(total % 100) : 99;
}
