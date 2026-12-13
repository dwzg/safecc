/* Signed overflow in int of operands promoted from unsigned short (C17 6.3.1.1p2, 6.5p5). */
unsigned short a = 65535, b = 65535;
int main(void) { return (a * b) & 1; }
