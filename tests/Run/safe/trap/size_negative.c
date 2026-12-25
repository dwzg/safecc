/* An index before the first element of the array that every call passes (C17 6.5.6p8). */
static void set(short *p, int i) { p[i] = 1; }
int main(void) {
  static short a[3];
  for (int i = 2; i >= -1; i--) set(a, i);
  return a[0];
}
