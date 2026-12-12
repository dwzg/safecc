/* Volatile objects (C17 6.7.3p7): compound assignment, increment and
   decrement read the object once and write it once, and evaluate the
   lvalue once (6.5.16.2p3); members of structures with qualified types. */
static volatile unsigned char regs[4] = {1, 2, 3, 4};
static int idx;
static int next(void) { return idx++; }
struct dev { volatile int ctrl; volatile short data; };
static struct dev d = {10, 20};
int main(void) {
  regs[next()] += 10;            /* the index is evaluated once */
  regs[next()] <<= 2;
  int a = regs[next()]++;
  int b = ++regs[next()];
  struct dev *p = &d;
  p->ctrl |= 0x100; p->data -= 25; d.ctrl ^= 1; int c = d.data--; int e = --p->ctrl;
  return (regs[0] + regs[1] + regs[2] + regs[3] + a + b + idx + d.ctrl + d.data + c + e) & 0xff;
}
