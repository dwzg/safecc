/* C17 6.7.5p2: no alignment specifier in a typedef */
typedef _Alignas(8) int T;
int main(void) { return 0; }
