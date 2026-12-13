/* Signed overflow in a compound assignment of long long (C17 6.5.16.2p3, 6.5p5). */
long long a = 9223372036854775807LL;
int main(void) { a += 1; return (int)(a & 1); }
