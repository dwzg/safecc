/* Two declarations of a pointer with types that are not compatible (C17 6.7p4). */
struct s *p; struct s { int a; }; union u *p; union u { int a; }; int main(void) { return 0; }
