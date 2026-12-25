/* the size that a declaration in a block gives holds there only, before a tentative definition (C17 6.2.7p4, 6.5.3.4p1) */
int f(void) { extern int a[3]; return a[0]; } int a[]; int g(void) { return sizeof a; }
int main(void) { return f() + g(); }
