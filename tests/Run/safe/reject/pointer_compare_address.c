/* A pointer compared with the address of an object (C17 6.5.9p6): not
   in the profile yet, only pointers the function holds and null
   pointers are compared. */
static int x;
static int f(int *p) { return p == &x; }
int main(void) { return f(&x); }
