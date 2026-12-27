/* 6.5.3.2p1: the address of a register object, in parentheses, although the
   function has other operands of & that only name a register pointer. */
int main(void) {
  int a[2] = { 1, 2 };
  register int *p = a;
  int *q = &p[1];
  int **pp = &(p);
  return *q + **pp;
}
