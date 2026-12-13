/* `const` objects of 64-bit integer types (C17 6.7.3p6). On RV32 the
   front end makes them pairs of words, structures that are read as
   values. */
static const unsigned long long powers[5] = {
    1ULL, 1000ULL, 1000000ULL, 1000000000ULL, 1000000000000ULL
};
const long long bias = -1234567890123LL;

int main(void) {
    unsigned long long s = 0;
    for (int i = 0; i < 5; i++) s += powers[i] / 7u;
    long long t = (long long)(s % 1000u) + bias % 1000;
    return (int)(t & 127);
}
