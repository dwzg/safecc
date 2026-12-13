/* Arrays of 64-bit integers, and indices of 64-bit types (C17 6.5.2.1p2):
   on RV32 such an index is a pair of words, and its check is not one the
   profile takes. */
static long long fib[40];
unsigned long long mask[3] = {0xff00ff00ff00ff00, 1};

int main(void) {
    fib[1] = 1;
    for (long long i = 2; i < 40; i++) fib[i] = fib[i - 1] + fib[i - 2];
    unsigned long long k = 2;
    mask[k] = mask[0] >> 56 | mask[1] << 40;
    return (int)(fib[39] % 100) + (int)(mask[2] >> 40) + (int)(mask[k] & 255);
}
