/* A device whose registers take accesses of 32 bits only (C17 6.7.3p7): the
   interrupt controller of the `virt` machine, at 0x0c000000. The priority of
   the interrupt n is the register n; an access of another size is a fault, so
   the bit-fields must be read and written with their unit. The registers
   and the UART are read, but the output does not depend on what they give. */
struct uart {
  unsigned char thr, ier, fcr, lcr, mcr, lsr;
};
#define UART ((volatile struct uart *)0x10000000)

struct source {
  volatile unsigned level : 3;
  volatile unsigned : 5, other : 8;
};
#define SOURCE ((struct source *)0x0c000028)     /* that of the interrupt 10 */

static void put(const char *s) {
  for (; *s; s++) {
    while (!(UART->lsr & 0x20)) { }
    UART->thr = (unsigned char)*s;
  }
}

int main(void) {
  unsigned old = SOURCE->level;
  put("read\n");
  SOURCE->level = 5;
  put("written\n");
  SOURCE->level |= 2;
  SOURCE->level++;
  SOURCE->other--;
  put("updated\n");
  SOURCE->level = old;
  put("restored\n");
  return 0;
}
