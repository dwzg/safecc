/* C17 6.2.1p7: a parameter is not in scope in those before it */
int f(char (*p)[sizeof q], int q) { return 0; }
int main(void) { return f(0, 0); }
