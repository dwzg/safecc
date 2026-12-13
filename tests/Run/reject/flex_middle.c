/* C17 6.7.2.1p18: a flexible array member is the last member */
struct s { int n; int a[]; int m; };
int main(void) { return 0; }
