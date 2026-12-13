/* C17 6.5.2.1p1: a subscript has integer type. */
int main(void) { int a[2] = { 0, 0 }; return a[1.0L]; }
