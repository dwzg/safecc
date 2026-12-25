/* Arrays that only a pointer that moves assigns (C17 6.3.2.1p2, 6.5.6p8): the check
   follows the loops whose condition compares pointers at places that it knows. */
struct pt { int x; short y; };

static int text(void) {
  char b[6];
  char *d = b;
  const char *s = "hello";
  while (d != b + 6) *d++ = *s++;
  int n = 0;
  for (const char *p = b; *p; p++) n += *p;
  return n % 100;
}

int main(void) {
  int a[5];
  for (int *p = a; p < a + 5; p++) *p = (int)(p - a) + 1;
  int s = 0;
  for (int i = 0; i < 5; i++) s = s * 3 + a[i];
  int c[4];
  int *q = c + 4;
  while (q > c) *--q = s;
  struct pt t[3];
  const struct pt *end = t + 3;
  for (struct pt *p = t; p != end; ++p) {
    p->x = 2;
    if (p == t + 1) { p->y = 9; continue; }
    p->y = 3;
  }
  return (s + c[0] - c[3] + t[0].x * t[1].y + t[2].y + text()) % 251;
}
