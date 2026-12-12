/* C17 6.3.2.3p7: a pointer converted to a type it is not aligned for */
static char buf[8];
int main(void) { int *p = (int *)(buf + 1); return p != 0; }
