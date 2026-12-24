/* Two storage-class specifiers (C17 6.7.1p2). */
extern static int f(void); static int f(void) { return 0; } int main(void) { return f(); }
