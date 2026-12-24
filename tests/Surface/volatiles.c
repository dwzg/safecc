#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Volatile objects in memory (C17 6.7.3p7, 5.1.2.3p2): one access each. */
volatile int v = 3; volatile unsigned char b = 255; static volatile unsigned r[3];
struct d { volatile int st; int plain; } dev;
int f(volatile int *p) { return *p + 1; }
int main(void) {
  int n = 0;
  int t = v; T(t == 3); v = 5; T(v == 5); v += 2; T(v == 7); T(v++ == 7); T(v == 8); T(--v == 7);
  b++; T(b == 0); b -= 1; T(b == 255); b = 300; T(b == 44);
  T((v = 9) == 9); r[1] = 4; r[2] = r[1]; T(r[2] == 4); r[2] |= 3; T(r[2] == 7); T(f(&v) == 10);
  dev.st = 1; dev.plain = dev.st; dev.st = dev.st + 1; T(dev.st == 2 && dev.plain == 1);
  volatile int l[2]; l[0] = 1; l[1] = 2; T(l[0] == 1 && l[1] == 2); l[0] = l[1]; T(l[0] == 2);
  while (v) v--; T(v == 0); v; (void)v; T(sizeof v++ == 4 && v == 0);
  int i = 0; for (v = 0; v < 3; v++) i += 2; T(i == 6);
  return 0;
}
