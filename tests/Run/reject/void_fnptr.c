/* C17 6.5.16.1p1: a pointer to void assigned to a pointer to a function */
static int f(void) { return 0; }
int main(void) { void *v = 0; int (*g)(void) = f; g = v; return g != 0; }
