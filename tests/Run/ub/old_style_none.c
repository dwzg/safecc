/* C17 6.5.2.2p6: arguments for a function that is defined with none */
int f() { return 1; }
int main(void) { int (*p)() = f; return p(3); }
