/* a parameter with the name of an enumeration constant of the prototype (C17 6.7p3) */
static int f(enum { a } x, int a) { return a; }
int main(void){ return f(0, 0); }
