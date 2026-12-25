/* A has no known size in g: the declaration in f is not visible there (C17 6.2.7p4, 6.5.3.4p1). */
int f(void) { extern int a[3]; return a[0]; } int g(void) { extern int a[]; return sizeof a; } int a[3]; int main(void) { return f() + g(); }
