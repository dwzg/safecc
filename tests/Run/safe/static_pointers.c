/* Pointers of a function assigned the address of an object of static
   storage duration (C17 6.2.4p3: it lives as long as the program), of a
   part of one, or of a part of what a pointer of the function points to
   (6.5.3.2p3); a string literal is such an array (6.4.5p6), converted to a
   pointer to its first character (6.3.2.1p3). */
struct point { int x; int y; };
struct box { struct point lo; struct point hi; };

static struct point origin = {3, 4};
static const int table[4] = {10, 20, 30, 40};
static int counters[3];

static int count(void) {
  static int calls;
  int *c = &calls;
  *c += 1;
  return *c;
}

/* A pointer into what a parameter points to. */
static int width(const struct box *b) {
  const struct point *lo = &b->lo;
  const struct point *hi = &b->hi;
  return hi->x - lo->x;
}

static void bump(int i) {
  int *p = &counters[i];
  *p += i + 1;
}

int main(void) {
  const char *s = "hello";
  struct point *o = &origin;
  const int *t = table;
  const int *last = &table[3];
  int *y = &origin.y;
  struct box b = {{1, 2}, {6, 9}};
  int r = 0;
  o->x += 1;
  *y = 5;
  r += o->x + origin.y;      /* 4 + 5 */
  r += *t + *last;           /* 10 + 40 */
  r += *s;                   /* 'h' = 104 */
  r += width(&b);            /* 5 */
  for (int i = 0; i < 3; i++) bump(i);
  r += counters[0] + counters[2];   /* 1 + 3 */
  count();
  r += count();              /* 2 */
  return r % 256;
}
