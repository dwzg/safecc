/* The size that the declaration in f gives a is known in its block only (C17 6.2.7p4, 6.5.3.4p1). */
extern int a[]; static int f(void) { extern int a[5]; return a[0]; } static int g(void) { return sizeof a; } int a[5] = { 1 }; int main(void) { return f() + g(); }
