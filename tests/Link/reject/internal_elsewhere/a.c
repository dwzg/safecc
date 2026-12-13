/* C17 6.2.2p2: the function with internal linkage of b.c is not the one
that this unit calls, which has no definition (C17 6.9p5). */
int g(void);
int main(void) { return g(); }
