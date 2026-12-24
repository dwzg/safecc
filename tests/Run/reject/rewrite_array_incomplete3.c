/* A parameter that is an array of an incomplete structure type (C17 6.7.6.2p1). */
struct inc; int f(struct inc a[static 2]); int main(void) { return 0; }
