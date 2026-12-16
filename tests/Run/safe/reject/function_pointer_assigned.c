/* A parameter that is a pointer to a function is called or passed on,
   not assigned (C17 6.5.16.1p1): the profile knows what it points to only
   from the call that gave it. */
static int inc(int x) { return x + 1; }
static int dec(int x) { return x - 1; }
static int apply(int (*f)(int), int x) {
  if (x > 3) f = dec;
  return f(x);
}
int main(void) { return apply(inc, 5); }
