/* A function with a parameter is called through a pointer without a prototype
   and without an argument (C17 6.5.2.2p6). */
static int twice(int x) { return 2 * x; }
int main(void) {
  int (*f)() = twice;
  return f();
}
