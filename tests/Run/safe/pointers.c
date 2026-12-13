/* Pointers to objects as parameters (C17 6.5.3.2, 6.5.2.3p4, 6.9.1p10):
   the address of an object, of a member or of an element is passed, and
   the function reads and assigns the object through it. */
struct state { int count; int hist[4]; };
static struct state gs;
static const struct state ks = {7, {1, 2, 3, 4}};
static void bump(struct state *s, int d) { s->count += d; s->hist[d & 3]++; }
static int get(const struct state *s) { return s->count + s->hist[1]; }
static void swap(int *a, int *b) { int t = *a; *a = *b; *b = t; }
static void twice(struct state *s) { bump(s, 1); bump(s, 2); swap(&s->count, &s->hist[0]); }
int main(void) {
  struct state st = {0, {0}};
  int x = 1, y = 2;
  bump(&st, 1);
  swap(&x, &y);
  swap(&st.count, &st.hist[1]);
  twice(&gs);
  twice(&st);
  return get(&st) + x + get(&ks) + get(&gs);
}
