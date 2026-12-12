/* C17 6.7.2.1: a member name is declared once */
struct s { int a : 3; int a : 2; } v; int main(void) { return v.a; }
