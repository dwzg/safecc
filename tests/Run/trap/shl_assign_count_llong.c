/* A compound shift of int by a negative long long (C17 6.5.7p3, 6.5.16.2p3). */
long long n = -4294967295LL;
int main(void) { int x = 1; x <<= n; return x; }
