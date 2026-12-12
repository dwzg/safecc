/* C17 6.7.2.3p2: one tag for a structure and a union */
struct s { int x; };
int main(void) { union s *p = 0; return p != 0; }
