/* The eighth and the ninth parameter have two types each (C17 6.7p4, 6.7.6.3p15). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, long j); static int f(int a, int b, int c, int d, int e, int g, int h, long i, int j) { return i + j; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
