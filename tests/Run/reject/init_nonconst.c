/* C17 6.7.9p4: an initializer for a static object that is not constant */
static int f(void) { return 1; }
static int x = f();
int main(void) { return x; }
