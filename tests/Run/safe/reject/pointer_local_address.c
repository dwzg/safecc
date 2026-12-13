/* A pointer of the function assigned the address of an object of the
   function (C17 6.5.3.2p3): the check does not follow the lifetime of
   that object (6.2.4p2) yet; not in the profile. */
int main(void) {
  int x = 1;
  int *p = &x;
  return *p;
}
