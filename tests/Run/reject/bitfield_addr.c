/* C17 6.5.3.2p1: the operand of & is not a bit-field */
struct s { int b : 3; } v; int main(void) { return &v.b != 0; }
