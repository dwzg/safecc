/* C17 6.9.1p6, 6.7p3: a parameter is declared once */
int f(a) int a; int a; { return a; }
int main(void) { return 0; }
