/* C17 6.5.3.2p1: a parameter declared with register has no address. */
static int f(register int a) { int *p = &a; return *p; }
int main(void) { return f(0); }
