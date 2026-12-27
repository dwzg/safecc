/* A control loop, as firmware has one: main never returns (C17 5.1.2.3p6).
   Every turn polls the UART of the `virt` machine of QEMU at 0x10000000 and
   writes to it; what it writes depends on the status register, whose bit 0 says that
   a character has arrived. beat.out is the beginning of the output. */
struct uart {
  unsigned char thr, ier, fcr, lcr, mcr, lsr;
};
#define UART ((volatile struct uart *)0x10000000)

static unsigned n;

static void put(unsigned char c) {
  while (!(UART->lsr & 0x20)) { }
  UART->thr = c;
}

int main(void) {
  while (1) {
    unsigned char status = UART->lsr;
    if (status & 1) put('!');
    put((unsigned char)('0' + n % 10));
    put(n % 3 == 2 ? '\n' : ' ');
    n++;
  }
}
