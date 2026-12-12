/* C17 6.5.8p2: a pointer compared with an integer */
int main(void) { int a = 1; int *p = &a; return p < 1; }
