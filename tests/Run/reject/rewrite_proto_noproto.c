/* The prototype in g does not declare f in k, where the one of the definition does (C17 6.2.7p4, 6.5.2.2p2). */
int f(); int g(void) { int f(int x); return f(1); } int h(void) { return f(1, 2); } int f(int x) { return x; } int k(void) { return f(1, 2); } int main(void) { return 0; }
