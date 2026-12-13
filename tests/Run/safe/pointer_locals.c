/* Objects of pointer type of a function in the safe profile (C17 6.2.4p6,
   6.5.16.1): declared in a block or a parameter, assigned pointers the
   function holds and null pointers, by a statement. */
#include <stddef.h>

struct node { int key; int val; };

static int largest(const int *a, const int *b, const int *c) {
  const int *best = a;
  if (*b > *best)
    best = b;
  if (*c > *best)
    best = c;
  return *best;
}

/* the first of two that is not a null pointer */
static int first(const int *p, const int *q) {
  const int *r;
  r = p;
  if (!r)
    r = q;
  if (r == NULL)
    return -1;
  return *r;
}

static void bump(struct node *a, struct node *b, int which) {
  struct node *t = NULL;
  if (which)
    t = a;
  else
    t = b;
  t->val = t->val + t->key;
}

/* a parameter assigned */
static int pick(int *p, int *q, int use_q) {
  if (use_q)
    p = q;
  *p = *p + 1;
  return *p;
}

/* the declaration is reached in each iteration, and the pointer is
   assigned before it is read (6.2.4p6) */
static int sum3(const int *a, const int *b, const int *c) {
  int s = 0;
  for (int i = 0; i < 3; i++) {
    const int *p;
    if (i == 0)
      p = a;
    else if (i == 1)
      p = b;
    else
      p = c;
    s += *p;
  }
  return s;
}

int main(void) {
  int x = 4, y = 9, z = 2;
  struct node n1 = {1, 10}, n2 = {2, 20};
  int r = largest(&x, &y, &z);                                  /* 9 */
  r += first(NULL, &z) + first(&x, &y) + first(NULL, NULL) * 3; /* 12 */
  bump(&n1, &n2, 1);
  bump(&n1, &n2, 0);
  r += n1.val + n2.val;                                         /* 45 */
  r += pick(&x, &y, 0) + pick(&x, &y, 1);                       /* 60 */
  r += sum3(&x, &y, &z);                                        /* 77 */
  return r;
}
