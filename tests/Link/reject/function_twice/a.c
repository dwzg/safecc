/* C17 6.9p5: one external definition of a function in the program. */
int f(void) { return 1; }
int main(void) { return f(); }
