/* C17 6.7.2.1p13: a member of an anonymous structure is a member of the structure around it */
struct s { int a; struct { int b; int a; }; }; int main(void) { return 0; }
