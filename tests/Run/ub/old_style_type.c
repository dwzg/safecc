/* C17 6.5.2.2p6: the promoted type of an argument is not that of the parameter */
int f();
int main(void) { return f(1.0); }
int f(a) int a; { return a; }
