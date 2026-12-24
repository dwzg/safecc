/* A conversion to an integer type that does not have the value (C17 6.3.1.4p1). */
static int f(signed char c) { return c; } int main(void) { double d = -129; return f(d + 0.5) + f(d); }
