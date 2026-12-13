/* C17 6.2.2p7: internal linkage, then external. */
static int x;
int x;
int main(void) { return x; }
