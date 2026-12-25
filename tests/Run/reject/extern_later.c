/* A function that uses an identifier declared with extern in a block of the
   function before it (C17 6.2.1p4, 6.5.1p2). */
static int f(void) { extern int g; return g; }
static int h(void) { return g; }
int g;
int main(void) { return f() + h(); }
