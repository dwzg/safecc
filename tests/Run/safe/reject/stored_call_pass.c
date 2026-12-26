/* A stored pointer to a function is not passed on: it may be null, and a
   parameter that is a pointer to a function is called without a check
   (C17 6.5.2.2p1). */
static int inc(int x) { return x + 1; }
static int (*hook)(int) = inc;
static int apply(int (*f)(int), int x) { return f(x); }
int main(void) { return apply(hook, 5); }
