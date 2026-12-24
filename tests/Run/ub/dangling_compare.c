/* C17 6.2.4p2: the value of a pointer is indeterminate when the object it
   points to has reached the end of its lifetime; even == may not use it */
static int *leak(void) { int x = 3; return &x; }
int main(void) { int *p = leak(); return p == 0; }
