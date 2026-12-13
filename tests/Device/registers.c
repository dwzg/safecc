/* The registers of a device as the members of a structure
   (C17 6.5.2.3p4): `UART->lsr` is a volatile access at the address of the
   structure plus the offset of the member. */
struct uart {
  unsigned char thr, ier, fcr, lcr, mcr, lsr;
};
#define UART ((volatile struct uart *)0x10000000)

static void put(unsigned char c) {
  while (!(UART->lsr & 0x20)) { }
  UART->thr = c;
}

static void number(unsigned long n) {
  if (n >= 10) number(n / 10);
  put((unsigned char)('0' + n % 10));
}

int main(void) {
  unsigned long a = 1, b = 1;
  for (int i = 0; i < 40; i++) {
    number(a);
    put(i % 8 == 7 ? '\n' : ' ');
    unsigned long c = a + b;
    a = b;
    b = c;
  }
  return (int)(a % 100);
}
