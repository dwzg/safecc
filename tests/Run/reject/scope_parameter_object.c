/* C17 6.2.1p4, 6.7p3: a parameter and an object of the body have one scope */
int f(int x) { int x = 1; return x; }
int main(void) { return f(0); }
