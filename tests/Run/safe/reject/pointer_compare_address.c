/* A pointer compared with the address of an object of the function
   (C17 6.5.9p6): not in the profile yet, the check does not follow the
   lifetime of such an object (6.2.4p2). Addresses of objects of static
   storage duration are compared (stage 24). */
static int f(int *p) { int x = 1; return p == &x; }
int main(void) { int y = 0; return f(&y); }
