/* C17 6.5.6p8: a pointer more than one past the end of an array, never used */
static int a[4];
int main(void) { int *p = a + 5; return p != a; }
