/* A singly linked list whose nodes come from a static pool, with a free
   list: push, append, reverse, remove and sum. */
#include <stddef.h>

struct node {
  int value;
  struct node *next;
};

#define POOL 32
static struct node pool[POOL];
static struct node *free_list;

static void pool_init(void) {
  free_list = NULL;
  for (int i = POOL - 1; i >= 0; i--) {
    pool[i].next = free_list;
    free_list = &pool[i];
  }
}

static struct node *node_alloc(int value) {
  struct node *n = free_list;
  if (n == NULL) return NULL;
  free_list = n->next;
  n->value = value;
  n->next = NULL;
  return n;
}

static void node_free(struct node *n) {
  n->next = free_list;
  free_list = n;
}

static struct node *push(struct node *head, int value) {
  struct node *n = node_alloc(value);
  if (n == NULL) return head;
  n->next = head;
  return n;
}

static struct node *append(struct node *head, int value) {
  struct node *n = node_alloc(value);
  if (n == NULL) return head;
  if (head == NULL) return n;
  struct node *p = head;
  while (p->next != NULL) p = p->next;
  p->next = n;
  return head;
}

static struct node *reverse(struct node *head) {
  struct node *prev = NULL;
  while (head != NULL) {
    struct node *next = head->next;
    head->next = prev;
    prev = head;
    head = next;
  }
  return prev;
}

static struct node *remove_value(struct node *head, int value) {
  struct node **pp = &head;
  while (*pp != NULL) {
    if ((*pp)->value == value) {
      struct node *dead = *pp;
      *pp = dead->next;
      node_free(dead);
    } else {
      pp = &(*pp)->next;
    }
  }
  return head;
}

static int length(const struct node *p) {
  int n = 0;
  for (; p != NULL; p = p->next) n++;
  return n;
}

int main(void) {
  pool_init();
  struct node *list = NULL;
  for (int i = 1; i <= 10; i++) list = append(list, i * i % 7);
  list = push(list, 100);
  list = reverse(list);
  list = remove_value(list, 2);
  int weighted = 0, pos = 1;
  for (struct node *p = list; p != NULL; p = p->next) weighted += pos++ * p->value;
  return length(list) * 10 + weighted % 10;
}
