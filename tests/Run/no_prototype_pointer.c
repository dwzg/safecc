/* Pointers to functions without a prototype, T (*)() (C17 6.7.6.3p14), called
   without arguments (6.5.2.2p6): an object, a member, elements of an array, a
   typedef name, a parameter, a returned value. Their type is compatible with
   that of a function without parameters (6.7.6.3p15). */
typedef int (*op)();
typedef void handler();

struct entry { const char *name; int (*run)(); };
union any { int (*f)(); long n; };

static int count;
static int one(void) { return 1; }
static int seven(void) { return 7; }
static void tick(void) { count++; }
static int twice(int x) { return 2 * x; }

static struct entry table[] = { { "one", one }, { "seven", &seven } };
static int (*start)() = 0;
static op ops[3] = { one, seven };
static void (*hooks[2])() = { tick, tick };

static op pick(int i) { return i ? seven : one; }
static int call(int (*f)()) { return f ? f() : 100; }
static int fire(handler *h) { h(); (*h)(); return count; }

int main(void) {
  int r = 0;
  op p = seven;
  union any u;
  int (*typed)(void) = p;            /* to a prototype and back (6.5.16.1p1) */
  int (*other)() = twice;            /* its parameter is its own promotion */
  r += start == 0;                                       /* 1 */
  start = one;
  r += start();                                          /* 1 */
  for (int i = 0; i < 2; i++) r += table[i].run();       /* 8 */
  r += (*ops[1])() + (ops[2] ? 50 : 0);                  /* 7 */
  for (int i = 0; i < 2; i++) hooks[i]();
  r += fire(tick);                                       /* 4 */
  r += pick(0)() + pick(1)();                            /* 8 */
  r += call(p) + (call(0) == 100);                       /* 8 */
  u.f = one;
  r += u.f() + ((op)typed == p);                             /* 2 */
  r += ((int (*)(int))other)(1);                         /* 2 */
  r += sizeof p == sizeof(void *);                       /* 1 */
  return r;                                              /* 42 */
}
