/* Arithmetic on a pointer to an array of unknown size (C17 6.5.6p2). */
int t[]; static int f(void) { return &t + 1 != 0; } int t[2]; int main(void) { return f(); }
