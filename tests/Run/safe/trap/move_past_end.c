/* A pointer that moves is read through one past the last element (C17
   6.5.6p8): the check in front of the read ends the program. */
int main(void) {
  int a[4] = {1, 2, 3, 4};
  int s = 0;
  for (const int *p = a; ; p++) {
    s += *p;
    if (s > 100) break;
  }
  return s;
}
