/* An index that leaves the region of the device (C17 6.5.6p8). */
struct plic { volatile unsigned priority[1024]; };
#define PLIC ((struct plic *)0x0c000000)
int main(void) {
  unsigned i = 1025;
  PLIC->priority[i] = 1;
  return 0;
}
