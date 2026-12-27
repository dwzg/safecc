/* An address in a device is no pointer into an object, so that arithmetic on
   it is undefined (C17 6.5.6p8), also as an index of an array of registers;
   the message says what to write. */
struct plic { volatile unsigned priority[1024]; };
#define PLIC ((struct plic *)0x0c000000)
int main(void) {
  unsigned i = 10;
  PLIC->priority[i] = 1;
  return 0;
}
