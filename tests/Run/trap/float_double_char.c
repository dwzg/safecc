/* A double assigned to an unsigned char, which does not have its integral part (C17 6.3.1.4p1). */
int main(void) { double d = 256; unsigned char c = 1; c = d; return c; }
