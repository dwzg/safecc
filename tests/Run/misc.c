/* Smaller points of the language: operands that are not evaluated
   (C17 6.5.3.4p2, 6.5.13p4, 6.5.14p4, 6.5.15p4), null pointer constants
   (6.3.2.3p3), _Bool (6.3.1.2), volatile objects (6.7.3p7), typedef names
   for function and array types, and deep recursion. */
#include <stdbool.h>
#include <stddef.h>

static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

static int calls;
static int count(int v) { calls++; return v; }

typedef int binary(int, int);
typedef binary *binary_ptr;
typedef int triple[3];
static binary max, min;                       /* two functions declared through a typedef name */
static int max(int a, int b) { return a > b ? a : b; }
static int min(int a, int b) { return a < b ? a : b; }
static int fold(binary_ptr f, triple t) { return f(f(t[0], t[1]), t[2]); }
static int first(triple *t) { return (*t)[0] + sizeof *t / sizeof **t; }

static volatile int port;
static volatile unsigned char status = 3;

static int depth(int n) { return n == 0 ? 0 : 1 + depth(n - 1); }
static unsigned fib(unsigned n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }

struct big { int a[40]; };
static struct big fill(int seed) { struct big b; for (int i = 0; i < 40; i++) b.a[i] = seed + i; return b; }
static int last(struct big b) { return b.a[39]; }
static int large(void) {
  struct big big = fill(100);
  int grid[20][20];
  for (int i = 0; i < 20; i++) for (int j = 0; j < 20; j++) grid[i][j] = i ^ j;
  int s = 0; for (int i = 0; i < 20; i++) s += grid[i][19 - i];
  return s + last(big) * 3 + last(fill(7)) + sizeof big;
}

int main(void) {
  int a[10];
  /* sizeof does not evaluate its operand */
  mix(sizeof(count(1)) == sizeof(int)); mix(sizeof a[count(2)]); mix(sizeof(a) / sizeof(*a)); mix(calls);
  /* && and || evaluate the right operand only if needed; ?: one of its arms */
  mix(count(0) && count(5)); mix(calls); mix(count(1) || count(5)); mix(calls);
  mix(count(1) ? count(7) : count(8)); mix(calls);
  mix((count(3), count(4))); mix(calls);
  /* null pointer constants */
  int *p = 0; char *q = (void *)0; void *v = NULL; int (*f)(int) = 0; binary_ptr g = NULL;
  mix(p == 0); mix(q == NULL); mix(v == 0); mix(f == 0); mix(g == (void *)0); mix(!f);
  p = 1 ? a : 0; mix(p == a); p = 0 ? a : (void *)0; mix(p == NULL);
  v = 1 ? (void *)a : (void *)q; mix(v == a);
  const int *cp = 1 ? a : (const int *)0; mix(cp == a);
  /* _Bool: any nonzero scalar converts to 1 */
  bool b = a; mix(b); b = p; mix(b); b = 0x100; mix(b); b = -1; mix(b + b); b = !b; mix(b);
  b = 2; b++; mix(b); b--; mix(b); b--; mix(b);    /* 1, 0, then 0 - 1 converts to 1 */
  /* volatile objects: every access is made */
  port = 5; port = port + 1; mix(port); status |= 0x80; mix(status); mix(status >> 1);
  volatile int *vp = &port; *vp = 9; a[0] = *vp; mix(a[0] + port);   /* in one expression the two reads would be unsequenced (6.5p2) */
  /* typedef names for function and array types */
  triple t = {4, 9, 2};
  mix(fold(max, t)); mix(fold(min, t)); mix(first(&t)); mix(sizeof(triple) / sizeof(int));
  binary_ptr table[] = {max, min}; mix(table[1](3, -3)); mix((1 ? max : min)(5, 6));
  /* recursion and large objects on the stack */
  mix(depth(2000)); mix(fib(15)); mix(large());
  return h % 251;
}
