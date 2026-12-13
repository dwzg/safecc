/* Signed overflow of a product computed as long long and assigned to int (C17 6.5.16.2p3). */
long long b = 4294967299LL;
int main(void) { int x = 2147483647; x *= b; return x & 1; }
