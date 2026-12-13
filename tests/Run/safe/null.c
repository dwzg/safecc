/* Null pointers in the safe profile (C17 6.3.2.3p3): a pointer parameter
   may be null, a null pointer constant is an argument for it, and the
   function compares it with a null pointer (6.5.9p6), also as a
   condition (6.8.4.1p2) and as the operand of ! (6.5.3.3p5). */
#include <stddef.h>
#include <safecc.h>

struct node { int value; int weight; };

static int value_or(const int *p, int dflt) {
  if (p)
    return *p;
  return dflt;
}

static void set(int *p, int v) {
  if (p != NULL)
    *p = v;
}

static int score(const struct node *n) {
  return !n ? 0 : n->value * n->weight;
}

static int both(const int *p, const int *q) {
  return (p == 0) + (NULL == q) * 2 + (0 != p && q != 0) * 4;
}

/* a pointer passed on, null or not */
static int twice(const int *p) { return value_or(p, -1) + value_or(p, -1); }

/* no element of a counted pointer is read when the count is zero */
static int sum(const int *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += p[i];
  return s;
}

int main(void) {
  int x = 5;
  int a[3] = {1, 2, 3};
  struct node nd = {3, 4};
  int r = value_or(&x, 0) + value_or(NULL, 7);    /* 12 */
  set(&x, 9);
  set(0, 1);
  r += x;                                          /* 21 */
  r += score(&nd) + score(NULL);                   /* 33 */
  r += both(&x, 0) + both(0, &x) + both(&x, &x);  /* 33 + 2 + 1 + 4 = 40 */
  r += twice(&x) + twice(NULL);                    /* 40 + 18 - 2 = 56 */
  r += sum(a, 3) + sum(NULL, 0);                   /* 62 */
  return r;
}
