/* C17 6.7.6.3p15: the prototype has as many parameters as the definition */
int f(a) int a; { return a; } int f(int a, int b);
int main(void) { return 0; }
