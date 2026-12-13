/* A shift of long long by a count of 2^32, a long long (C17 6.5.7p3). */
long long a = 1, n = 4294967296LL;
int main(void) { return (int)(a >> n); }
