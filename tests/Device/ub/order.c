/* A pointer into a region and one to an object have no order (C17 6.5.8p5). */
int main(void) {
  int x = 0;
  volatile int *p = (volatile int *)0x0c000000;
  return p < &x;
}
