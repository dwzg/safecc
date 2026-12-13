/* C17 6.5.3.2p1: & is not applied to an object declared with register. */
int main(void) { register int r = 1; int *p = &r; return *p; }
