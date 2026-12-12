/* C17 6.9.1p12: the value of a call of a function that returned none */
static int f(int x) { if (x) return 1; }
int main(void) { return f(0); }
