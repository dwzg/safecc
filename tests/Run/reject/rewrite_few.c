/* An argument too few (C17 6.5.2.2p2). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int p) { return i + p; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5); }
