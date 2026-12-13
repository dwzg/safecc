/* C17 6.7.5p2: no alignment specifier for an object declared with register */
void g(void) { register _Alignas(8) int r; }
int main(void) { return 0; }
