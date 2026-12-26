/* Pointers to pointers (C17 6.7.6.1): to a link of a list, to an object of
   static storage duration, and to an object of the function that a call
   fills (6.5.3.2p3) or that it reads and assigns. */
struct node { int key; struct node *next; };
static struct node pool[8], *head, *spare;

static void setup(void) {
  for (int i = 0; i < 8; i++) { pool[i].next = spare; spare = &pool[i]; }
}

static void insert(int key) {                 /* in order */
  struct node *n = spare, **link = &head;
  if (!n) return;
  spare = n->next;
  n->key = key;
  while (*link && (*link)->key < key) link = &(*link)->next;
  n->next = *link;
  *link = n;
}

static int take(int key, struct node **out) { /* fills *out on every path */
  *out = 0;
  for (struct node **p = &head; *p; p = &(*p)->next)
    if ((*p)->key == key) {
      *out = *p;
      *p = (*p)->next;
      (*out)->next = 0;
      return 1;
    }
  return 0;
}

static void swap(struct node **a, struct node **b) {
  struct node *t = *a;
  *a = *b;
  *b = t;
}
static void bump(int **p) { **p += 1; }

int main(void) {
  setup();
  static const int keys[] = {5, 3, 9, 1, 7};
  for (int i = 0; i < 5; i++) insert(keys[i]);
  struct node *a, *b;
  if (!take(3, &a) || a->key != 3 || a->next) return 1;
  if (take(4, &b) || b) return 1;
  if (head->key != 1 || head->next->key != 5) return 2;
  b = head;
  swap(&a, &b);
  if (a->key != 1 || b->key != 3) return 3;
  swap(&head, &spare);
  int free = 0, listed = 0;
  for (struct node *n = head; n; n = n->next) free++;
  for (const struct node *n = spare; n; n = n->next) listed += n->key;
  if (free != 3 || listed != 22) return 4;
  static int cell = 40, *at = &cell, **far = &at;
  bump(&at);
  bump(far);
  return **far;
}
