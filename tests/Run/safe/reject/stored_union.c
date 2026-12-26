/* A pointer in a union (C17 6.7.2.1p16) is not in the profile: a store to
   another member may leave bytes that are no pointer (6.2.6.1p5). */
static union { int *p; long n; } u;
int main(void) { u.p = 0; return u.p != 0; }
