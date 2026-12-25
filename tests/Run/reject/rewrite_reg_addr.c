/* The address of the ninth parameter, which is declared with register (C17 6.5.3.2p1). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, register int p) { return *&p; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
