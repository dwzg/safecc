/* A union (C17 6.7.2.1p16): its members overlap. */
union u { int i; unsigned u; };
int main(void) { union u v; v.i = 3; return v.i; }
