/* Arrays of different sizes, and an index that is not constant: a check against the smaller
   one could end a program that has a meaning, as this one. */
static int at(const int *p, int i) { return p[i]; }
int main(void) {
  int a[4] = {1, 2, 3, 4}, b[2] = {5, 6};
  return at(a, 3) + at(b, 1);
}
