/* The way through the program depends on what the registers of the device
   answer (C17 5.1.2.3p6, 6.7.3p7): the bits of the status register, and what is
   read from the scratch register, choose what is written. An idle UART
   answers 0x60 to a read of the status. */
struct uart {
  unsigned char thr, ier, fcr, lcr, mcr, lsr, msr, scr;
};
#define UART ((volatile struct uart *)0x10000000)

static int put(unsigned char c) {
  int turns = 0;
  while (!(UART->lsr & 0x20)) turns++;
  UART->thr = c;
  return turns;
}

int main(void) {
  unsigned char status = UART->lsr;
  int r = 0;
  if (status & 1) {                 /* a character has arrived */
    put('c');
    r += 16;
  } else {
    put('-');
  }
  switch (status & 0x60) {
  case 0x60: put('i'); r += 1; break;
  case 0x20: put('b'); r += 2; break;
  default: put('?'); r += 4;
  }
  for (unsigned i = 0; i < 3; i++) {
    unsigned base = 0x10000000;     /* an address computed as an integer */
    unsigned char s = *(volatile unsigned char *)(base + 5);
    put((unsigned char)('0' + i + (s & 1u)));
  }
  put('\n');
  return r;
}
