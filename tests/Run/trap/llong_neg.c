/* The negation of the least long long (C17 6.5.3.3p3, 6.5p5). */
long long a = -9223372036854775807LL - 1;
int main(void) { long long y = -a; return (int)(y & 1); }
