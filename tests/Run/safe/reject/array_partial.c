/* An element of an array of automatic storage duration read before every
   element is assigned (C17 6.2.4p6, 6.3.2.1p2): the profile takes a read
   only once the whole array is assigned. */
int main(void) { int a[4]; a[0] = 1; return a[0]; }
