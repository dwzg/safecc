/* static in an array declarator that is not that of a parameter (C17 6.7.6.2p1). */
int main(void) { return sizeof(int[static 2]); }
