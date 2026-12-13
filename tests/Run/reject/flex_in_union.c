/* C17 6.7.2.1p3: a union with such a structure is no member of a structure */
struct s { int n; int a[]; }; union u { struct s s; int k; }; struct t { union u u; };
int main(void) { return 0; }
