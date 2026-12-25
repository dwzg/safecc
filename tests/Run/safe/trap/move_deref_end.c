/* One past the last element is formed and compared, and then read (C17 6.5.6p8). */
int main(void) {
  int a[4] = {1, 2, 3, 4};
  const int *p = a;
  while (p != a + 4) p++;
  return *p;
}
