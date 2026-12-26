/* A pointer to an object of the function is stored through a pointer to a
   pointer (C17 6.2.4p2). */
struct node { int key; struct node *next; };
static struct node *head;
static void push(struct node **list, struct node *n) { n->next = *list; *list = n; }
int main(void) { struct node a = {1, 0}; push(&head, &a); return head->key; }
