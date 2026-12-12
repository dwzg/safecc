/* C17 6.7.2.1p5: a bit-field has an integer type */
struct s { int *b : 3; } v; int main(void) { return v.b != 0; }
