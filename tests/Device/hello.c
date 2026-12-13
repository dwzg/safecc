/* A polled UART (a 16550, as the `virt` machine of QEMU has one at
   0x10000000): the registers are reached by volatile accesses through
   pointers made from integers (C17 6.3.2.3p5, 6.7.3p7), and the accesses
   are the observable behaviour of the program (5.1.2.3p6). */
#define THR (*(volatile unsigned char *)0x10000000)
#define LSR (*(volatile unsigned char *)0x10000005)

static void put(char c) {
  while ((LSR & 0x20) == 0) { }
  THR = c;
}

int main(void) {
  const char *s = "hello, world\n";
  while (*s) put(*s++);
  return 3;
}
