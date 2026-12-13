/* Signed overflow of ++ on long long (C17 6.5.2.4p2, 6.5p5). */
long long a = 9223372036854775807LL;
int main(void) { a++; return (int)(a & 1); }
