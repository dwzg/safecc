/* C17 6.7.6.3p15: a parameter of a prototype for a function declared without one is its own promotion */
int f(); int f(char c) { return c; }
int main(void) { return 0; }
