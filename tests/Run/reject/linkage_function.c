/* C17 6.2.2p7: a function with external linkage, then with internal. */
int f(void);
static int f(void) { return 0; }
int main(void) { return f(); }
