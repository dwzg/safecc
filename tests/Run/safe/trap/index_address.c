/* The address of an element outside the array (C17 6.5.3.2p3, 6.5.6p8):
   a pointer of the profile points to an object, so the index of `&a[i]`
   is checked as that of `a[i]` is. */
static int tab[4] = {1, 2, 3, 4};
static int get(const int *p) { return *p; }
int main(void) {
  int s = 0;
  for (int i = 0; i <= 4; i++) s += get(&tab[i]);
  return s;
}
