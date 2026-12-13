/* A program of the safe profile with a bound on its memory (no recursion)
   that drives a UART through the members of a structure at the address
   of the device (C17 6.3.2.3p5, 6.5.2.3p4, 6.7.3p7). Each access is to a
   register of the platform's device, aligned for its type; the check of
   the profile knows that from the address. */
struct uart {
  unsigned char thr, ier, fcr, lcr, mcr, lsr, msr, scr;
};
#define UART ((volatile struct uart *)0x10000000)

static void put(unsigned char c) {
  while (!(UART->lsr & 0x20)) { }
  UART->thr = c;
}

static void number(unsigned n) {
  unsigned p = 1;
  while (p <= n / 10) p *= 10;
  while (p > 0) {
    put((unsigned char)('0' + n / p % 10));
    p /= 10;
  }
}

int main(void) {
  unsigned a = 0, b = 1;
  for (int i = 0; i < 30; i++) {
    /* the scratch register holds what the program writes to it */
    UART->scr = (unsigned char)i;
    number(a);
    put(i % 6 == 5 ? '\n' : ' ');
    unsigned c = a + b;
    a = b;
    b = c;
  }
  return (int)(a % 100);
}
