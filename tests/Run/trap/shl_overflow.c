/* A left shift whose result is not representable (C17 6.5.7p4). */
int n = 31;
int main(void) { int x = 1; return (x << n) & 1; }
