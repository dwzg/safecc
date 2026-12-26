/* `+=` reads the bit-field once more, unsequenced with the right operand
   (C17 5.1.2.3p2, 6.5p2, 6.5.16.2p3). */
struct s { volatile unsigned a : 3, b : 3; } x;
int main(void) { x.a += x.a; return 0; }
