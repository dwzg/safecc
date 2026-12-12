/* C17 6.7.2.1p4: a bit-field of width 0 has no declarator */
struct s { int a; int b : 0; } v; int main(void) { return v.a; }
