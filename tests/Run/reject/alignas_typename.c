/* C17 6.7.5p2: no alignment specifier in a type name */
int z = sizeof(_Alignas(8) int);
int main(void) { return 0; }
