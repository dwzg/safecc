/* C17 6.7.2.1p4: the width is at most that of the type */
struct s { int b : 33; } v; int main(void) { return v.b; }
