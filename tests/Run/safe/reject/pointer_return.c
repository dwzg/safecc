/* A function that returns a pointer it was given, where a call gives it
   the address of an object of automatic storage duration (C17 6.8.6.4p3,
   6.2.4p2). Where every call gives it a pointer to an object of static
   storage duration, it may return it (stored_list.c). */
static int *f(int *p) { return p; }
int main(void) { int x = 1; return *f(&x); }
