/* C17 6.8.6.4p1: return without an expression in a function that returns a value */
static int f(void) { return; }
int main(void) { return f(); }
