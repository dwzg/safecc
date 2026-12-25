/* The pointer one past the last element of an array is C (6.5.3.2p3,
   6.5.6p8), but a pointer of the profile points to an object. */
static int get(const int *p) { return p != 0; }
int main(void) { int a[4] = {0}; return get(&a[4]); }
