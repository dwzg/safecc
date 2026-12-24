/* The size that the declaration in the inner block gives a is known there only (C17 6.2.7p4, 6.5.3.4p1). */
extern int a[]; static int g(void) { { extern int a[3]; } return sizeof a / sizeof a[0]; } int a[3]; int main(void) { return g(); }
