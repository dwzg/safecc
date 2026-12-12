/* C17 6.7p3 (6.2.1p4): a parameter declared again in the body */
static int f(int a) { int a = 2; return a; }
int main(void) { return f(1); }
