/* What a function returns, a null pointer or a pointer to an object of
   static storage duration (C17 6.8.6.4p3, 6.2.4p3), passed at once to
   another function or compared with a pointer the caller holds
   (6.5.9p6): the object lives as long as the program. */
#include <stddef.h>
struct slot { int key; int val; };
static struct slot slots[3] = {{1, 10}, {2, 20}, {3, 30}};
static struct slot spare;

static struct slot *find(int key) {
  for (int i = 0; i < 3; i++)
    if (slots[i].key == key) return &slots[i];
  return NULL;
}
static struct slot *or_spare(int key) {
  if (find(key) != NULL) return find(key);
  return &spare;
}
static int value(const struct slot *s) { return s ? s->val : -1; }
static void bump(struct slot *s) { s->val++; }

int main(void) {
  int r = value(find(2)) + value(find(9));
  bump(or_spare(3));
  bump(or_spare(7));
  struct slot *s = find(1);
  if (s == find(1)) r += 100;
  if (or_spare(5) != s) r += 1000;
  return (r + value(or_spare(3)) + spare.val) % 256;
}
