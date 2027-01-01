/* A function without a prototype may be assigned to a pointer to a function with parameters (C17 6.7.6.3p15), but it
   has none, and a call with an argument is undefined (6.5.2.2p6). */
int f() { return 1; }

int main(void) {
  int (*p)(int) = f;
  return p(2);
}
