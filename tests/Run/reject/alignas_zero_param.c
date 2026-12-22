/* C17 6.7.5p2: no alignment specifier for a parameter, not even _Alignas(0) */
int f(_Alignas(0) int x) { return x; }
int main(void) { return f(0); }
