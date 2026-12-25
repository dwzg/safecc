/* A pointer that moves is taken before the first element (C17 6.5.6p8). */
int main(void) {
  static int a[4];
  int *p = a;
  p--;
  return p == a;
}
