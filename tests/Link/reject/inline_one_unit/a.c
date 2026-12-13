/* C17 6.7.4p7, 6.9p5: an inline definition is no external definition. */
inline int f(void) { return 3; }
int main(void) { return f(); }
