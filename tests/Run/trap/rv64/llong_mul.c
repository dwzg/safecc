/* Signed overflow of a product of long longs (C17 6.5p5). */
long long big = 3037000500LL;
int main(void) { long long y = big * big; return (int)(y & 1); }
