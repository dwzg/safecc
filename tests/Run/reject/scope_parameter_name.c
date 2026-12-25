/* C17 6.7p3: a parameter and an enumeration constant of the parameter list */
int f(enum { A = 7 } A) { return A; }
int main(void) { return f(1); }
