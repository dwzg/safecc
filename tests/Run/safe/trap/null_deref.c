/* A null pointer dereferenced (C17 6.5.3.2p4): the check of the
   safe profile ends the program. */
#include <stddef.h>
struct node { int value; int next; };
static int value(const struct node *n) { return n->value; }
int main(void) {
  struct node a = {1, 0};
  return value(&a) + value(NULL);
}
