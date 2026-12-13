/* C17 6.7.5p4: not less strict than the alignment of the type */
struct s { _Alignas(1) int m; };
int main(void) { return 0; }
