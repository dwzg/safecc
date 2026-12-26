/* The address of an object of pointer type (C17 6.5.3.2p3) that holds the
   address of an object of the function: a function that is given it may
   store the pointer anywhere, where it outlives the object (6.2.4p2). */
static int f(int **p) { return **p; }
int main(void) { int x = 1; int *q = &x; return f(&q); }
