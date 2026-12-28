/* An array of unknown size declared again with other elements (C17 6.7p4, 6.7.6.2p6). */
extern int t[]; static int f(void) { return t[0]; } unsigned t[2]; int main(void) { return f(); }
