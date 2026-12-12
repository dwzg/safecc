/* C17 6.5.3.2p4: indirection through a null pointer */
static int get(const int *p) { return *p; }
int main(void) { return get(0); }
