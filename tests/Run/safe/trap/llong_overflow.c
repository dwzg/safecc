/* A 64-bit signed sum that is not representable (C17 6.5p5): status 134
   for both targets; on RV32 the function on pairs of words checks it. */
static long long big = 9223372036854775807LL;
static long long add(long long a, long long b) { return a + b; }
int main(void) { return (int)add(big, 1); }
