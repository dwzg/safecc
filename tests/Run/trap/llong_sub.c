/* Signed overflow of a difference of long long (C17 6.5p5). */
long long a = -9223372036854775807LL, b = 2;
int main(void) { long long y = a - b; return (int)(y & 1); }
