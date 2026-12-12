/* C17 6.7.2.1p4: the width is an integer constant expression */
int n = 3; struct s { int b : n; } v; int main(void) { return v.b; }
