/* C17 6.7.5p2: no alignment specifier in a typedef, not even _Alignas(0) */
typedef _Alignas(0) int t;
int main(void) { return 0; }
