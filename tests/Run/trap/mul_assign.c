/* Signed overflow of *= in a loop, on a variable kept in a register (C17 6.5p5). */
int main(void) { int x = 65536; int i; for (i = 0; i < 3; i++) x *= x; return x & 1; }
