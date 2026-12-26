/* The address of an object that points to a function is taken (C17
   6.5.3.2p3): the check does not follow assignments through it. */
static int one(void) { return 1; }
int main(void) { int (*f)(void) = one, (**g)(void) = &f; return (*g)(); }
