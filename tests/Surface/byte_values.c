#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Values of character type that carry a byte of a pointer or an indeterminate
   one (C17 6.2.6.1p4, p5, 6.5p7): through every place that keeps such a value,
   and the number where one is used. */
struct pad { char c; int *p; };
static unsigned char glob;
static unsigned char id(unsigned char c) { return c; }
static void through(void *d, const void *s, unsigned k, unsigned n) {
  unsigned char *a = d; const unsigned char *b = s;
  static signed char st;
  for (unsigned i = 0; i < n; i++) switch (k) {
    case 0: { char c = (char)b[i]; a[i] = (unsigned char)c; break; }
    case 1: { signed char c = (signed char)b[i]; signed char e = c; ((signed char *)a)[i] = e; break; }
    case 2: glob = b[i]; a[i] = glob; break;
    case 3: st = (signed char)b[i]; ((signed char *)a)[i] = st; break;
    case 4: a[i] = id(b[i]); break;
    case 5: { unsigned char t[2] = {b[i], 0}; t[1] = t[0]; a[i] = t[1]; break; }
    case 6: { struct { unsigned char u; int v; } w = {b[i], 1}, x; x = w; a[i] = x.u; break; }
    case 7: { unsigned char c; a[i] = (c = b[i]); break; }
    case 8: { unsigned char c = b[i], e = ((void)i, c); a[i] = e; break; }
    default: { unsigned char c = b[i]; unsigned char (*f)(unsigned char) = id; a[i] = f(c); break; }
  }
}
int main(void) {
  int n = 0, x = 5, y = 6;
  int *p = &x, *q;
  for (unsigned k = 0; k < 10; k++) { q = 0; through(&q, &p, k, sizeof q); T(q == &x && *q == 5); }
  /* the padding of s has never been stored to */
  struct pad s, t; s.c = 1; s.p = &y;
  for (unsigned k = 0; k < 10; k++) { t.p = 0; through(&t, &s, k, sizeof t); T(t.c == 1 && *t.p == 6); }
  /* a member without a value, which is copied and stored to afterwards */
  struct pad u, v; u.p = &x; through(&v, &u, 0, sizeof v); v.c = 3; T(v.c + *v.p == 8);
  /* the old value of c++ is the byte itself */
  { unsigned char *a = (unsigned char *)&p, b[sizeof p], c; q = 0;
    for (unsigned i = 0; i < sizeof p; i++) { c = a[i]; b[i] = c++; ((unsigned char *)&q)[i] = b[i]; }
    T(*q == 5); }
  /* a volatile object holds it too (6.7.3p7) */
  { volatile unsigned char c; q = 0;
    for (unsigned i = 0; i < sizeof p; i++) { c = ((unsigned char *)&p)[i]; ((unsigned char *)&q)[i] = c; }
    T(*q == 5); }
  /* a byte is a number where one is used: that of the address (6.3.2.3p6) */
  { unsigned long a = 0; unsigned char *b = (unsigned char *)&p;
    for (unsigned i = 0; i < sizeof p; i++) a |= (unsigned long)b[i] << (8 * i);
    T(a == (unsigned long)p && (int *)a == p && *(int *)a == 5); }
  /* and of a plain object, signed and unsigned (6.3.1.3) */
  { int m = 0x0180ff7f; char *c = (char *)&m; unsigned char *b = (unsigned char *)&m; signed char *z = (signed char *)&m;
    T(b[0] == 127 && b[1] == 255 && b[2] == 128 && b[3] == 1 && z[1] == -1 && z[2] == -128 && c[0] == 127);
    b[0] = b[1]; z[2]++; T((m & 0xffff) == 0xffff && z[2] == -127); }
  return 0;
}
