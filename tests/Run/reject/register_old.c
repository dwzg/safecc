/* C17 6.5.3.2p1, 6.9.1p6: a parameter declared with register in a declaration list. */
static int f(a) register int a; { int *p = &a; return *p; }
int main(void) { return f(0); }
