int f(int *p) { return *p; }
int main(void) { int x = 3; return f(&x); }
