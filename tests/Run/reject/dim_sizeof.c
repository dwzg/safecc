/* The size of an array of unknown size, which a later declaration completes (C17 6.5.3.4p1). */
extern int t[]; static int f(void) { return sizeof (t); } int t[2]; int main(void) { return f(); }
