/* An array filled through a pointer that moves is not known to be assigned
   (C17 6.3.2.1p2). */
int main(void) {
  int a[5];
  for (int *p = a; p < a + 5; p++) *p = 3;
  int s = 0;
  for (int i = 0; i < 5; i++) s += a[i];
  return s;
}
