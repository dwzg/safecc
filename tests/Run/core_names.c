/* Objects of a block whose names are taken in the core program by objects
   with static storage duration (C17 6.2.1p4: the inner declaration hides
   only the identifier it declares). The elaborator once gave the local x
   the core name of the global x__1. */
int x__1 = 5;
int x__2 = 7;
int x;
static int y__1 = 11;
int y;

static int f(void) {
  int x = 3;
  int y = 13;
  { int x = 17; y += x; }
  return x__1 * 1000 + x__2 * 100 + y__1 + x + y;
}

int main(void) {
  return f() == 5000 + 700 + 11 + 3 + 30 ? 0 : 1;
}
