/* C17 6.2.1p4: the scope of a declaration in a prototype ends with it */
int f(enum { A = 7 } e);
int main(void) { return A; }
