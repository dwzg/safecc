/* Unary minus of the least int (C17 6.5.3.3p3, 6.5p5). */
int main(void) { int x = -2147483647 - 1; int y = -x; return y & 1; }
