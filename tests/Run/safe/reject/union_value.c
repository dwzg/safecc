/* A union as a value (C17 6.5.16.1p1). */
union u { int i; unsigned u; };
static union u f(union u a) { return a; }
int main(void) { union u v; v.i = 3; return f(v).i; }
