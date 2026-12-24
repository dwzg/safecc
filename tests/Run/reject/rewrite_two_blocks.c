/* X has no known size in the second block: the declaration in the first is not visible there (C17 6.2.7p4, 6.5.3.4p1). */
int g(void) { { extern int x[4]; x[0] = 1; } { extern int x[]; return sizeof x; } } int x[4]; int main(void) { return g(); }
