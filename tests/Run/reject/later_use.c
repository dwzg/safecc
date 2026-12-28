/* A member of a structure that is not complete yet (C17 6.5.2.3p2). */
struct s; static struct s *p; static int f(void) { return p->a; } struct s { int a; }; int main(void) { return 0; }
