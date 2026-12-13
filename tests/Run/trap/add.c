/* Signed overflow of + (C17 6.5p5). */
int f(int a, int b) { return a + b; }
int main(void) { int x = 2147483647; return f(x, 1) & 1; }
