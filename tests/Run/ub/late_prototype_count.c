/* C17 6.5.2.2p6: more arguments than the function, which gets a prototype later, has parameters */
int f();
int main(void) { return f(42, 1); }
int f(int a) { return a; }
