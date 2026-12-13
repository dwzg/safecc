/* C17 6.7.6.3p15: the prototype has the promoted type of the parameter */
int f(char); int f(c) char c; { return c; }
int main(void) { return 0; }
