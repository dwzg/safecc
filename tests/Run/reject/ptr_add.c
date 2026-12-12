/* C17 6.5.6p2: two pointers are added */
int main(void) { int a[2] = {1, 2}; int *p = a; return (p + p) != 0; }
