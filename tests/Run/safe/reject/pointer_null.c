/* A null pointer as an argument (C17 6.3.2.3p3). */
static int f(int *p) { return 1; }
int main(void) { return f(0); }
