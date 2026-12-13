/* C17 6.7.4p2: a function specifier in the declaration of a parameter. */
int f(inline int a) { return a; }
int main(void) { return f(0); }
