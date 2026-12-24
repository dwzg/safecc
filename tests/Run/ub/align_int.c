/* C17 6.3.2.3p5: a conversion of an integer to a pointer may give a pointer
   that is not correctly aligned; the access through it is undefined
   (6.5.3.2p4, footnote 102). In align.c the conversion of a pointer is. */
int main(void) {
  int a[2] = {1, 2};
  int *p = (int *)((unsigned long)a + 1);
  return *p;
}
