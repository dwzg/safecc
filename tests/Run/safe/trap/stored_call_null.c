/* A call through a stored pointer that is null (C17 6.5.2.2p1, 6.3.2.3p3):
   the program ends there with status 134. */
static int one(void) { return 1; }
static int (*const table[2])(void) = {one};
int main(void) {
  int s = 0;
  for (int i = 0; i < 2; i++) s += table[i]();
  return s;
}
