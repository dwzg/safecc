/* A conversion to an integer type that does not have the value (C17 6.3.1.4p1). */
int main(void) { double x = 2147483647.5; x += 0.5; return (int)x; }
