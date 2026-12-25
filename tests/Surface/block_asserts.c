/* Static assertions in blocks (C17 6.7.10, 6.8.2): on types and objects of the
   block, between statements and declarations, and at labels. */
#include <stddef.h>
#include <limits.h>
struct msg { char kind; short len; unsigned body[2]; };
#define BUILD_CHECK(c) _Static_assert(c, #c)
static int f(int n) {
  BUILD_CHECK(sizeof(int) == 4);
  typedef struct { char tag; int v; } item;
  _Static_assert(sizeof(item) == 8 && offsetof(item, v) == 4, "layout");
  int a[5] = { n };
  _Static_assert(sizeof a / sizeof a[0] == 5, "length");
  enum { K = 3 };
  for (int i = 0; i < K; i++) { _Static_assert(K < 4 && CHAR_BIT == 8, ""); a[i] += i; }
  switch (n) { _Static_assert(1, "in a switch"); case 1:; _Static_assert(K, "after a label"); return a[2]; default:; }
  _Static_assert(offsetof(struct msg, body) == 4, "the last item");
  return a[0];
  _Static_assert(sizeof(struct msg) == 12, "not reached");
}
int main(void) { _Static_assert(1, ""); return f(1) + f(5) - 7; }
