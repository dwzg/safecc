/* A pointer of the function assigned the address of an object of the
   function that is declared in a block inside the pointer's (C17
   6.5.3.2p3): the object's lifetime ends at the end of that block
   (6.2.4p6), and the pointer would then be indeterminate (6.2.4p2); not in
   the profile. */
int main(void) {
  int *p;
  {
    int x = 1;
    p = &x;
  }
  return *p;
}
