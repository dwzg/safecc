/* C17 6.2.1p4, 6.7.2.3p1: a type of the parameter list is defined again in the body */
struct s { char c; };
int f(struct s { int a, b; } *p) { struct s { long a[4]; }; return 0; }
int main(void) { return f(0); }
