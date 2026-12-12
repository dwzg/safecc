/* C17 6.7.6.3p10: void among other parameters */
static int f(void, int x) { return x; }
int main(void) { return f(1); }
