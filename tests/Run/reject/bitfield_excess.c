/* C17 6.7.9p2, p9: unnamed bit-fields take no initializer */
struct s { int a : 3; int : 5; int b : 2; } v = { 1, 2, 3 }; int main(void) { return v.a; }
