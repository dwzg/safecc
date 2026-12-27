/* Arrays of registers, as drivers have them (C17 6.5.6p8, p9, 6.5.8p5; 6.3.2.3p5
   leaves pointers to registers to the implementation, and safecc takes a region
   of a device for an array): the priorities of the interrupt controller of the
   `virt` machine, by index, by a pointer that walks through them, and by
   distance and order. The output does not depend on what the registers give. */
struct plic { volatile unsigned priority[1024]; };
#define PLIC ((struct plic *)0x0c000000)
/* the second unit of a run of bit-fields lies behind the first (6.7.2.1p11) */
struct pair {
  volatile unsigned a : 20;
  volatile unsigned b : 20;
};
#define PAIR ((struct pair *)0x0c000028)
#define UART ((volatile unsigned char *)0x10000000)
enum { THR = 0, LSR = 5 };

static void put(int c) {
  while (!(UART[LSR] & 0x20)) { }
  UART[THR] = (unsigned char)c;
}

static void fill(volatile unsigned *p, volatile unsigned *end, unsigned v) {
  while (p < end) *p++ = v;
}

int main(void) {
  volatile unsigned *first = PLIC->priority + 1, *last = &PLIC->priority[8];
  unsigned sum = 0;
  for (unsigned i = 1; i < 8; i++) PLIC->priority[i] = i;
  fill(first, last, 3);
  for (volatile unsigned *p = last; p-- > first; ) {
    unsigned a = p[0], b = p[1 - 1];
    sum += a == b;
  }
  put('0' + (int)(last - first));               /* 7 */
  put(first < last && last >= first ? '<' : '?');
  first += 2;
  first -= 1;
  put('0' + (int)(first - PLIC->priority));     /* 2 */
  put(first == (volatile unsigned *)0x0c000008u ? '=' : '?');
  /* one past the end of the region, which is not accessed */
  put(PLIC->priority + 1024 > last ? 'e' : '?');
  PAIR->b = 5;
  PAIR->a = PAIR->b;
  fill(PLIC->priority + 1, PLIC->priority + 12, 0);
  put('\n');
  return sum <= 7 ? 0 : 1;
}
