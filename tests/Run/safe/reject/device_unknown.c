/* A volatile write through a pointer made from an integer: the platform
   of the check (no --device) has no device there, so the access is
   undefined (C17 6.5.3.2p4) and the program is not in the profile. */
int main(void) {
  *(volatile unsigned char *)0x10000000 = 'a';
  return 0;
}
