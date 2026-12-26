/* A stored pointer that is null is dereferenced (C17 6.5.3.2p4): the
   program ends there with status 134. */
struct node { int key; struct node *next; };
static struct node a = {1}, *head = &a;
int main(void) { return head->next->key; }
