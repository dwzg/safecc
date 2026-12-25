/* Pointers that move from the first element of an array to one past the last
   (C17 6.5.6p8, 6.5.8p5): arrays the function names, by one and by two elements,
   and backwards from the end. */
static int a[4] = {1, 2, 3, 4};

struct pt { int x, y; };
static struct pt t[3] = {{1, 2}, {3, 4}, {5, 6}};

int main(void) {
  int s = 0;
  for (int *p = a; p != a + 4; p++) s += *p;
  int b[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  const int *end = b + 8;
  for (const int *p = b; p < end; ++p) s += *p;
  for (const int *p = b; p < b + 8; p += 2) s += *p;
  for (const int *p = b + 8; p != b; ) s = (s * 2 + *--p) % 1000;
  for (struct pt *p = t; p < t + 3; p++) { p->x += 1; s += p->x * p->y; }
  struct pt *q = t + 3;
  while (q > t) { q--; s += q->x; }
  const int *p = &b[0];
  p += 3; s += *p; p -= 2; s += *p; s += p[0];
  return s % 251;
}
