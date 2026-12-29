int main(void) { int a[2] = { 0 }; int (*p)[] = &a; return sizeof *p; } /* C17 6.5.3.4p1: the array type is incomplete */
