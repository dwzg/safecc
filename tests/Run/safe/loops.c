/* Every loop form, with break and continue, and variables assigned on
   some paths only before they are read on all. */
int main(void) {
  int s = 0;
  for (int i = 0; i < 10; i++) {
    if (i == 3) continue;
    if (i == 8) break;
    s += i;
  }
  int j = 0;
  while (1) {
    j++;
    if (j > 5) break;
  }
  int k;
  do {
    k = j * 2;
    j--;
  } while (j > 0);
  int t;
  if (s > 10) t = 1; else t = 2;
  unsigned u = 0;
  for (;;) { u += 3; if (u > 20) break; }
  int q;
  for (q = 0; q < 4; q++) ;
  return s + k + t + (int)u + q;
}
