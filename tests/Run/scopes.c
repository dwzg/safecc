/* Scopes and name spaces of identifiers (C17 6.2.1, 6.2.3), linkage and
   storage duration (6.2.2, 6.2.4), and declarations at file scope (6.9). */
static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

int counter;                    /* a tentative definition (6.9.2p2) */
int counter;
extern int limit;               /* defined below */
int twice(int);                 /* declared before its definition */
static int table[];             /* completed below */
extern int table2[];
typedef int T;
typedef int T;                  /* the same type again (6.7p3) */
enum color { RED, GREEN = 5, BLUE, LAST = BLUE + GREEN };
struct pair { T first; T second; };
struct list;                    /* an incomplete type, completed below */
static struct list *head;
struct list { int v; struct list *next; };

static int next(void) { static int n = 10; return n++; }
static int other(void) { static int n; n += 2; return n; }

static int shadow(int x) {
  int r = x;                    /* 1 */
  {
    int x = r + 1;              /* 2 */
    r += x;                     /* 3 */
    { int x = r * 10; r += x; } /* 33 */
    r += x;                     /* 35 */
  }
  for (int x = 0; x < 3; x++) { int r2 = x; r += r2; }   /* 38 */
  return r + x;                 /* 39 */
}

static int names(void) {
  /* T is a typedef name at file scope and an object here */
  T T = 3;
  struct pair pair = {T, T + 1};
  enum { RED = 40, AMBER };     /* hides the enumeration constant of the file */
  struct list { char c; } list; /* a new type in this scope */
  list.c = 'x';
  int pair2 = sizeof(struct list) + pair.first + pair.second + RED + AMBER + list.c;
  { struct pair { char only; }; pair2 += sizeof(struct pair); }
  pair2 += sizeof(struct pair) == 2 * sizeof(int);
  return pair2;
}

static int tags(void) {
  /* labels have their own name space, and so have the members of each structure */
  struct x { int x; } x;
  x.x = 4;
  goto x;
x:
  return x.x;
}

int limit = 7;
int twice(int v) { return v * 2; }
static int table[] = {1, 2, 3};
int table2[4];
int counter = 1;

static int late(void);          /* internal linkage, defined after its use */
int main(void) {
  struct list b = {2, 0}, a = {1, &b};
  head = &a;
  mix(head->next->v); mix(sizeof(struct list) >= sizeof(int) + sizeof(void *));
  mix(counter); mix(limit); mix(twice(limit)); mix(sizeof table / sizeof table[0]); mix(table[2]);
  mix(sizeof table2 / sizeof(int)); mix(table2[3]);
  mix(RED + GREEN + BLUE + LAST); mix(sizeof(enum color) == sizeof(int));
  mix(next()); mix(next()); mix(other()); mix(other()); mix(next());
  mix(shadow(1)); mix(names()); mix(tags()); mix(late());
  int main = 3;                 /* an object named like the function */
  mix(main);
  return h % 251;
}
static int late(void) { return counter + 41; }
