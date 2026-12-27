/* A pointer that was made from an integer and points neither to an object nor
   to a device does not move (C17 6.5.6p8). */
int main(void) {
  volatile int *p = (volatile int *)0x0d000000;
  return p + 1 != p;
}
