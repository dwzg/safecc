/* C17 6.2.2p7: external linkage, then internal. */
int x;
static int x;
int main(void) { return x; }
