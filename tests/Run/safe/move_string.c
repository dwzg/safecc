/* Pointers that move over strings: their length, a copy with its null character,
   the numbers of a text, and an array turned round from both ends. The function
   names the arrays. */
static char buf[16];

static unsigned len(void) {
  const char *s = "hello";
  unsigned n = 0;
  while (*s) { s++; n++; }
  return n;
}
static void turn(void) {
  char *lo = buf, *hi = buf + 5;
  while (lo < hi) {
    hi--;
    char t = *lo;
    *lo = *hi;
    *hi = t;
    lo++;
  }
}
static int numbers(void) {
  static const char text[] = "12 34 5";
  const char *p = text;
  int sum = 0;
  while (*p) {
    if (*p == ' ') { p++; continue; }
    int v = 0;
    while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0');
    sum += v;
  }
  return sum;
}

int main(void) {
  const char *s = "hello";
  char *d = buf;
  while ((*d++ = *s++)) ;
  long n = d - buf;
  turn();
  return (int)n * 10 + (buf[0] == 'o') + (buf[4] == 'h') + (int)len() + numbers();
}
