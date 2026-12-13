/* C17 6.7.6.3p15: the prototype has as many parameters as the definition */
int f(int); int f(a, b) int a, b; { return a; }
int main(void) { return 0; }
