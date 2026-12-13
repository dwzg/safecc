/* C17 6.7.6.3p15: no ellipsis in a prototype for a function declared without one */
int f(); int f(int a, ...) { return a; }
int main(void) { return 0; }
