/* A pointer of the function read before it is assigned (C17 6.2.4p6,
   6.3.2.1p2): not in the profile. */
static int f(int c, const int *q) {
  const int *p;
  if (c)
    p = q;
  return *p;
}
int main(void) { int x = 1; return f(1, &x); }
