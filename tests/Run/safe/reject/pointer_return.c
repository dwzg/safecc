/* A function that returns a pointer it was given (C17 6.8.6.4p3): not in
   the profile yet, it may point to an object of the caller, whose
   lifetime the check does not follow (6.2.4p2). A function may return a
   pointer to an object of static storage duration (stage 25). */
static int *f(int *p) { return p; }
int main(void) { int x = 1; return *f(&x); }
