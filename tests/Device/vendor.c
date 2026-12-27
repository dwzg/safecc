/* A driver in the form of a vendor's header (C17 6.3.2.3p5, 6.5.2.3p4,
   6.7.3p7): the registers are the volatile members of a structure at a constant
   address, set and cleared with |= and &= ~, which read a register once and write it
   once (6.5.16.2p3), and the driver takes the device as a parameter. */
typedef struct {
  volatile unsigned char thr, ier, fcr, lcr, mcr, lsr, msr, scr;
} UART_TypeDef;
#define UART_BASE 0x10000000u
#define UART ((UART_TypeDef *)UART_BASE)
#define IER_RX 1u
#define LCR_8BIT 3u
#define LSR_IDLE 0x20u

static void init(void) {
  UART->ier &= (unsigned char)~IER_RX;
  UART->lcr = LCR_8BIT;
  UART->fcr = 1;
  UART->ier |= 1;
  UART->scr = 0;
}

static void put(char c) {
  while (!(UART->lsr & LSR_IDLE)) ;
  UART->thr = c;
}

/* the same through a parameter */
static void write(UART_TypeDef *u, const char *s) {
  for (; *s; s++) {
    while (!(u->lsr & LSR_IDLE)) ;
    u->thr = *s;
    u->scr++;
  }
}

int main(void) {
  UART_TypeDef *const u = (UART_TypeDef *)UART_BASE;
  init();
  put('>');
  put(' ');
  write(UART, "vendor\n");
  write(u, "header\n");
  u->ier &= ~1;
  return 0;
}
