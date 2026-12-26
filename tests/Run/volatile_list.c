/* A list and a table of functions that an interrupt could change: volatile
   pointers as members, elements and automatic objects (C17 6.7.3p7).
   Expected exit status: 83. */
struct job { int cost; struct job *volatile next; int (*volatile run)(int); };

static int twice(int x) { return 2 * x; }
static int plus(int x) { return x + 1; }

static struct job pool[3] = {{3, 0, twice}, {5, 0, plus}, {7, 0, 0}};
static struct job *volatile head;
static const char *volatile name = "ab";

static void push(struct job *j) { j->next = head; head = j; }
static struct job *pop(void) {
  struct job *volatile j = head;
  if (j) head = j->next;
  return j;
}

int main(void) {
  int sum = 0, i;
  struct job *j;
  for (i = 0; i < 3; i++) push(&pool[i]);
  if (head != &pool[2] || head->next->next != pool) return 1;
  while ((j = pop()) != 0)
    sum += j->run ? j->run(j->cost) : j->cost;   /* 7, 6, 6 */
  if (sum != 19 || head) return 2;
  pool[0].run = pool[1].run;
  {
    int (*volatile f)(int) = pool[0].run;
    int *volatile slot[2];
    int a = 4, b = 9;
    slot[0] = &a; slot[1] = &b;
    *slot[0] += *slot[1];                         /* 13 */
    sum += (*f)(a) + (slot[0] == slot[1]);        /* 14 */
  }
  name = name + 1;
  return sum + (name[0] - 'a') + 49;              /* 19 + 14 + 1 + 49 */
}
