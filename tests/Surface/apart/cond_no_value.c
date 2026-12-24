/* C17 6.9.1p12, 6.8.3p2: a function of a structure type that ends without a
   value, called in a conditional expression whose value nothing uses. The
   standard gives 0, and so do the core semantics and the executable. */
struct pair { int a, b; };
static int n;
static struct pair f(int c) {
  struct pair p = {1, 2};
  n++;
  if (c > 1) return p;
}
int main(void) {
  n ? f(0) : f(1);
  return n - 1;
}
