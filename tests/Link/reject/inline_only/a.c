/* C17 6.7.4p7, 6.9p5: both units have an inline definition of f, which is
no external definition, and the program has none. */
inline int f(void) { return 3; }
int main(void) { return f(); }
