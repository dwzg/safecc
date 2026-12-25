/* Pointers into two arrays compared with a relational operator (C17 6.5.8p5). */
int main(void) {
  static int a[4], b[4];
  int *p = a, *q = b;
  p++; q++;
  return p < q;
}
