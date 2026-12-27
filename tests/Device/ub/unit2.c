/* The second unit of a run of bit-fields: its address is computed from that of
   the first, with arithmetic on an address in a device (C17 6.5.6p8). */
struct source {
  volatile unsigned a : 20;
  volatile unsigned b : 20;
};
#define SOURCE ((struct source *)0x0c000028)
int main(void) {
  SOURCE->b = 1;
  return 0;
}
