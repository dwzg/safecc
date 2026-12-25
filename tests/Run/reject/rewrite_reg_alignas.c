/* An alignment specifier with register (C17 6.7.5p2). */
int main(void) { register _Alignas(16) int *p = 0; return p != 0; }
