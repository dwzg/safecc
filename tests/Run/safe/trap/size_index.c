/* An index beyond the array that every call passes (C17 6.5.6p8). */
static int at(const int *p, int i) { return p[i]; }
int main(void) {
  int a[4] = {1, 2, 3, 4};
  static int b[4];
  return at(b, 3) + at(a, 3) + at(b, a[3]);
}
