/* C17 6.9.1p6: the declaration of a parameter has no initializer */
int f(a) int a = 1; { return a; }
int main(void) { return 0; }
