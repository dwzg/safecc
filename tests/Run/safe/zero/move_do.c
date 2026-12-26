/* An array filled through a pointer that moves, by a loop the check does not follow: a
   do statement. */
/* zero: main: a */
/* status: 15 */
int main(void) {
  int a[5];
  int *p = a;
  do *p++ = 3; while (p < a + 5);
  int s = 0;
  for (int i = 0; i < 5; i++) s += a[i];
  return s;
}
