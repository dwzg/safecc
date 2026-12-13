/* C17 6.2.2p2, 6.9p5: the object `q` of b.c has internal linkage. */
extern int q;
int main(void) { return q; }
