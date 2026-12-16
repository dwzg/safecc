/* Functions that return a pointer to an object of static storage
   duration, or a null pointer (C17 6.8.6.4p3, 6.2.4p3): such an object
   lives as long as the program, so the caller may hold the pointer and
   use it, whatever the function did. A lookup in a table of devices, an
   element of a constant table, a counter. */
#include <stddef.h>
struct dev { int id; int state; };
static struct dev devs[4] = {{1, 0}, {2, 0}, {3, 0}, {4, 0}};
static const int table[3] = {10, 20, 30};
static int counter;

static struct dev *dev_get(int i) {
  if (i < 0 || i >= 4) return NULL;
  return &devs[i];
}
static const int *entry(int i) {
  if (i == 0) return table;
  if (i == 1) return &table[1];
  return 0;
}
static int *count(void) { return &counter; }
static const int *again(int i) { return entry(i); }

int main(void) {
  struct dev *d = dev_get(2);
  int r = 0;
  if (d) { d->state = 5; r += d->id; }
  struct dev *n = dev_get(7);
  if (n == NULL) r += 10;
  const int *e = entry(1);
  if (e) r += *e;
  const int *f = again(0);
  if (f) r += *f;
  int *c = count();
  *c = *c + 1;
  const int *cc = count();
  r += *cc + devs[2].state;
  return r;
}
