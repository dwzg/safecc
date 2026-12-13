/* C17 6.7.5p2: no alignment specifier for a parameter */
void f(_Alignas(8) int a);
int main(void) { return 0; }
