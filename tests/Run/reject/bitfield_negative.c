/* C17 6.7.2.1p4: the width is not negative */
struct s { int b : -1; } v; int main(void) { return v.b; }
