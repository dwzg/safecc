/* The second translation unit: `struct node`, which a.c does not
complete, and its own `state` and `helper`. */
#include "shape.h"
struct node { int v; struct node *next; };
static struct node pool[8];
static int state;                  /* another object than a.c's */
static int helper(int v) { return v * 2; }
const char *const names[] = { "one", "two" };
extern int tentative;
int area(const rect *r) { return (r->b.x - r->a.x) * (r->b.y - r->a.y); }
void push(struct list *l, int v) {
  struct node *n = &pool[state++];
  n->v = v; n->next = l->head; l->head = n; l->n++;
  counter++;
  tentative = helper(state) + 1;   /* after 3 pushes: 7 */
}
int sum(const struct list *l) {
  int s = 0;
  for (struct node *n = l->head; n; n = n->next) s += n->v;
  return s;
}
