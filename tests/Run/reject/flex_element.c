/* C17 6.7.2.1p3: a structure with a flexible array member is no element of an array */
struct s { int n; int a[]; }; struct s arr[2];
int main(void) { return 0; }
