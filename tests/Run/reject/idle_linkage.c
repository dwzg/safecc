/* A function that is not used is declared with external and with internal linkage (C17 6.2.2p7; the behaviour is undefined, and compilers reject it). */
extern int f(int a); static int f(int a); int main(void) { return 0; }
