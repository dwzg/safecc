/* C17 6.7.2.1p3: a structure with a flexible array member is no member of a structure */
struct s { int n; int a[]; }; struct t { struct s s; int k; };
int main(void) { return 0; }
