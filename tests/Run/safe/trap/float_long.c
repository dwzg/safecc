/* A conversion to an integer type that does not have the value (C17 6.3.1.4p1). */
static float two63 = 9223372036854775808.0f; int main(void) { return (long long)two63 < 0; }
