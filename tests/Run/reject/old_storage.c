/* C17 6.9.1p6: the only storage-class specifier of a parameter is register */
int f(a) static int a; { return a; }
int main(void) { return 0; }
