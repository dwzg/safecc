/* C17 6.7.3p6: an attempt to modify a const object through another lvalue */
static const int k = 1;
int main(void) { int *p = (int *)&k; *p = 2; return k; }
