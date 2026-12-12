/* C17 6.5.2.3p1: . applied to a pointer */
struct s { int x; };
int main(void) { struct s v = {1}, *p = &v; return p.x; }
