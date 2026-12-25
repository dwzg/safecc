/* C17 6.5p2, 6.5.2.2p10: i++ and the value of i in the tenth argument are
   unsequenced. */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j, int k) { return a + b + c + d + e + g + h + i + j + k; }
int main(void) { int i = 1; return f(i++, 2, 3, 4, 5, 6, 7, 8, 9, i); }
