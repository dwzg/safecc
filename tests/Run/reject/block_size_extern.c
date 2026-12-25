/* the size that a declaration in a block gives holds there only (C17 6.2.7p4, 6.5.3.4p1) */
int f(void) { extern int a[3]; return a[0]; }
extern int a[]; int g(void) { return sizeof a; } int a[3];
int main(void) { return f() + g(); }
