/* Pointers that are members, elements and objects of static storage
   duration (C17 6.2.5p20, 6.7.2.1p3): a list over a static array of
   nodes, with a free list. Each is null or holds the address of an object
   of static storage duration, which lives as long as the program
   (6.2.4p3). */
struct node { int key; struct node *next; };
static struct node pool[6], *head, *spare;
static int used;

static void setup(void) {
  spare = 0;
  for (int i = 0; i < 6; i++) {
    pool[i].next = spare;
    spare = &pool[i];
  }
}

static struct node *take(int key) {
  struct node *n = spare;
  if (!n) return 0;
  spare = n->next;
  n->key = key;
  n->next = 0;
  used++;
  return n;
}

static void push(int key) {
  struct node *n = take(key);
  if (n) {
    n->next = head;
    head = n;
  }
}

/* a parameter that only ever gets such pointers: the function may return it */
static struct node *last(struct node *n) {
  while (n->next) n = n->next;
  return n;
}

static void drop_first(void) {
  struct node *n = head;
  head = n->next;
  n->next = spare;
  spare = n;
  used--;
}

static int sum(const struct node *n) {
  int s = 0;
  for (; n != 0; n = n->next) s += n->key;
  return s;
}

int main(void) {
  setup();
  for (int i = 1; i <= 8; i++) push(i);        /* two find no node */
  if (used != 6 || sum(head) != 21) return 1;
  struct node *l = last(head);
  l->next = 0;
  l->key += 10;
  l->key++;
  if (sum(head) != 32 || l != &pool[5]) return 2;
  drop_first();
  drop_first();
  if (used != 4 || head->key != 4 || head->next->key != 3) return 3;
  push(9);
  head->next->next->key *= 2;
  return sum(head) - 33 + (spare != 0 && spare->next == 0 ? 42 : 0);
}
