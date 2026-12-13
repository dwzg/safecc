/* C17 6.7.4p3: an inline definition of a function with external linkage
refers to an identifier with internal linkage. */
static int s;
inline int f(void) { return s; }
int main(void) { return 0; }
