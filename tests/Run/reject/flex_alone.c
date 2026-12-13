/* C17 6.7.2.1p18: a flexible array member comes after another named member */
struct s { int a[]; };
int main(void) { return 0; }
