/* C17 6.7.2.1p18, 6.7.9p2: a flexible array member has no initializer */
struct s { int n; int a[]; } x = { 1, { 2, 3 } };
int main(void) { return 0; }
