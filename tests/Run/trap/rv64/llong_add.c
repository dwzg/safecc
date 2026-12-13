/* Signed overflow of long long (C17 6.5p5). */
long long big = 9223372036854775807LL;
int main(void) { long long y = big + 1; return (int)(y & 1); }
