/* C17 6.8.6.4p1: return with an expression in a function that returns void */
static void f(void) { return 1; }
int main(void) { f(); return 0; }
