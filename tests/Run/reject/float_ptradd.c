/* C17 6.5.6p2: a pointer is added to an integer */
int main(void) { int t[4] = { 0 }; int *p = t; p = p + 1.0; return *p; }
