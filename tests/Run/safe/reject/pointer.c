/* An object of pointer type that is not a parameter (C17 6.7.6.1). */
int main(void) { int x = 3; int *p = &x; return *p; }
