/* C17 6.2.6.1p4: an int holds every value of unsigned char, so the bytes of q
   are those of p, and q represents the same pointer. */
int main(void) {
  int x = 0, *p = &x, *q;
  unsigned char *a = (unsigned char *)&p, *b = (unsigned char *)&q;
  for (unsigned i = 0; i < sizeof p; i++) { int c = a[i]; b[i] = (unsigned char)c; }
  return *q;
}
