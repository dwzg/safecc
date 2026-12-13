/* C17 6.7.5p2: no alignment specifier for a function */
_Alignas(8) int f(void);
int main(void) { return 0; }
