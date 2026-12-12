/* C17 6.7.2.3p1: a structure type defined twice */
struct s { int x; }; struct s { int x; };
int main(void) { return 0; }
