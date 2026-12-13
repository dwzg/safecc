/* The remainder where the quotient is not representable (C17 6.5.5p6). */
long long a = -9223372036854775807LL - 1, b = -1;
int main(void) { return (int)(a % b); }
