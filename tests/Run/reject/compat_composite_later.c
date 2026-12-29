/* C17 6.2.7p3, p4: the later declaration says that the parameter points to an array of 3 elements (6.5.2.2p2) */
int f(int (*a)[]); int f(int (*a)[3]); int main(void) { int b[4] = { 0 }; return f(&b); } int f(int (*a)[3]) { return 0; }
