/* An access to a register through a pointer that is not aligned for its
   type (C17 6.3.2.3p7). */
int main(void) {
  unsigned base = 0x0c000002;
  return (int)*(volatile unsigned *)base;
}
