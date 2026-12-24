/* A conversion to an integer type that does not have the value (C17 6.3.1.4p1). */
int main(void) { unsigned char c = 200; c *= 1.5; return c; }
