/* C17 6.2.1p4, 6.7p3: an enumeration constant of the parameter list and an object of the body have one scope */
int f(enum { A = 2 } e) { int A = 3; return A; }
int main(void) { return f(0); }
