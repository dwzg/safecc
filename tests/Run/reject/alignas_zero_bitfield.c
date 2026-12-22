/* C17 6.7.5p2: no alignment specifier for a bit-field, not even _Alignas(0),
   which has no effect elsewhere (6.7.5p6) */
struct s { _Alignas(0) int b : 3; };
int main(void) { return 0; }
