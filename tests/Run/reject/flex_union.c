/* C17 6.7.2.1p3: a member of a union has a complete type */
union u { int n; int a[]; };
int main(void) { return 0; }
