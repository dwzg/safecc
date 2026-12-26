/* Initialisers of pointers in objects of static storage duration (C17
   6.7.9p4, p10, p11, 6.6p9): addresses of such objects or of parts of
   them, string literals (6.4.5p6), null pointers, and nothing. */
struct pin { int number; const char *name; struct pin *twin; };
static int a[4] = {1, 2, 3, 4}, b;
extern struct pin left;
static struct pin right = {2, "right", &left};
struct pin left = {1, "left", &right};
static struct pin none = {3, 0, 0}, rest = {4};
static int *const cells[3] = {&a[1], &b, a};
static const int *view = &a[3];
static const char *const names[] = {"zero", "one", "two"};
static struct { struct pin *pins[2]; } board = {{&left, &right}};

int main(void) {
  if (left.twin->twin != &left || right.twin->number != 1) return 1;
  if (none.name || none.twin || rest.name || rest.twin) return 2;
  *cells[1] = *cells[0] + *cells[2];
  if (b != 3 || *view != 4) return 3;
  view = cells[0];                      /* a const is added (6.3.2.3p2) */
  if (*view != 2) return 4;
  int s = 0;
  for (int i = 0; i < 3; i++) s += *names[i] == 'z' || *names[i] == 'o' || *names[i] == 't';
  if (s != 3) return 5;
  for (int i = 0; i < 2; i++) board.pins[i]->number += 10;
  board.pins[0] = &none;
  board.pins[0]->number++;
  return left.number + right.number + none.number + *left.name - 'l' + 15;
}
