/* C17 6.5.3.4p1: sizeof is not applied to an incomplete type */
struct s { int n; int a[]; }; int z = sizeof(((struct s *)0)->a);
int main(void) { return 0; }
