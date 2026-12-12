/* C17 6.5.2.5p3: outside a function the initializers are constant expressions */
int f(void); int *p = (int[]){ f() }; int main(void) { return 0; }
