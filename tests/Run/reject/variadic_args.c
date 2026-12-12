/* C17 6.5.2.2p2: fewer arguments than named parameters */
int f(int n, ...) { return n; }
int main(void) { return f(); }
