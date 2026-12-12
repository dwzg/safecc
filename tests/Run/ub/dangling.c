/* C17 6.2.4p2: an object used after its lifetime */
static int *leak(void) { int x = 3; return &x; }
int main(void) { int *p = leak(); return *p; }
