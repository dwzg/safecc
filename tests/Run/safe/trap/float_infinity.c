/* A conversion to an integer type that does not have the value (C17 6.3.1.4p1). */
static float m = 3e38f; int main(void) { long long v = m * 10; return v != 0; }
