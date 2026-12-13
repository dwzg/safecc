/* C17 6.5.3.2p1: nor has a member of a structure declared with register. */
struct s { int a, b; };
int main(void) { register struct s v = { 1, 2 }; int *p = &v.b; return *p; }
