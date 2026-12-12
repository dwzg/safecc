/* C17 6.9p3: a function defined twice */
static int f(void) { return 1; }
static int f(void) { return 2; }
int main(void) { return f(); }
