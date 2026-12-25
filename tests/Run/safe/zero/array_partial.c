/* An element of an array of automatic storage duration read before it is
   assigned (C17 6.2.4p6, 3.19.2). */
/* zero: main: a */
/* status: 0 */
int main(void) { int a[4]; a[0] = 1; return a[1]; }
