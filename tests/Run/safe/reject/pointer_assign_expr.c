/* An assignment to a pointer inside an expression (C17 6.5.16): only an
   assignment that is a statement is in the profile. */
static int f(const int *q) {
  const int *p;
  if ((p = q) != 0)
    return *p;
  return 0;
}
int main(void) { int x = 1; return f(&x); }
