/* C17 6.7.5p2: no alignment specifier for a bit-field */
struct s { _Alignas(8) int b : 3; };
int main(void) { return 0; }
