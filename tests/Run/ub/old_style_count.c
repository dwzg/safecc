/* C17 6.5.2.2p6: a function without a prototype is called with another number of arguments than it has parameters */
int f();
int main(void) { return f(1); }
int f(a, b) int a, b; { return a + b; }
