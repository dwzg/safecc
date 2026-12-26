/* Pointers to functions in objects of static storage duration (C17 6.7.9p4,
   6.3.2.1p4): a constant table, members of structures, one that is assigned,
   and one that a function is given and stores. */
typedef int (*op)(int, int);
struct entry { char name; op run; const struct entry *next; };

static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
static int none(int a, int b) { return a ? 0 : b; }

static const op table[4] = {add, sub, &mul};         /* the last one is null */
static const struct entry menu[3] = {
  {'+', add, &menu[1]}, {'-', sub, &menu[2]}, {'*', mul, 0}};
static struct { op now; int calls; } state = {none, 0};
static op hook;

static int find(char c, int a, int b) {
  for (const struct entry *e = menu; e; e = e->next)
    if (e->name == c) return e->run(a, b);
  return -1;
}
static void set(op f) { state.now = f; }              /* a parameter is stored */
static int step(int a) { state.calls++; return state.now(a, state.calls); }
static int apply(op f, int a, int b) { return f(a, b); }

static void on(void) { state.calls = 100; }
static void (*const events[2])(void) = {on};

int main(void) {
  int s = 0;
  for (int i = 0; i < 4; i++)
    if (table[i]) s += table[i](7, i + 1);           /* 8 + 5 + 21 */
  if (s != 34) return 1;
  if (find('*', 6, 7) != 42 || find('-', 6, 7) != -1 || find('/', 6, 7) != -1) return 2;
  if (step(0) != 1) return 3;
  set(mul);
  if (step(5) != 10) return 4;
  state.now = &sub;
  if (step(5) != 2 || state.now != sub) return 5;
  if (hook) return 6;
  hook = table[0];
  if (hook == mul || hook(20, 3) != 23) return 7;
  if (apply(add, 1, 2) + apply(sub, 9, 4) != 8) return 8;
  events[0]();
  if (state.calls != 100) return 9;
  op best = none, other;                              /* objects of the function */
  for (int i = 0; i < 3; i++) if (table[i](3, 3) > best(3, 3)) best = table[i];
  other = best;
  if (other != mul || other(2, 4) != 8) return 10;
  hook = 0;
  return hook == 0 ? s : 11;
}
