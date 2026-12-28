/* An array completed with two sizes (C17 6.7p4, 6.7.6.2p6). */
extern int t[]; static int f(void) { return t[0]; } int t[2]; extern int t[3]; int main(void) { return f(); }
