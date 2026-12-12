/* C17 6.5.5p5: division by zero */
static int quot(int a, int b) { return a / b; }
int main(void) { return quot(1, 0); }
