/* A shift of int by a count of 2^32, a long long (C17 6.5.7p3). */
long long n = 4294967296LL;
int main(void) { int x = 1; return x << n; }
