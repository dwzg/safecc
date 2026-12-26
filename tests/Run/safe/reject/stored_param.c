/* A pointer that a function was given is stored, and a call gives it the
   address of an object of the caller (C17 6.2.4p2). */
struct node { int key; struct node *next; };
static struct node *head;
static void push(struct node *n) { n->next = head; head = n; }
int main(void) {
  static struct node a;
  struct node b = {2, 0};
  push(&a);
  push(&b);
  return head->key;
}
