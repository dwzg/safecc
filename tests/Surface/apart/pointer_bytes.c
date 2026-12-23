/* A pointer copied byte by byte (C17 6.2.6.1p4: the bytes are its object
   representation; 6.3.2.3p7). The copy is the same pointer, as memcpy would
   make it. The semantics keeps the provenance of a pointer in its bytes, and
   a byte that is read as an integer loses it: the copy points to nothing. */
int main(void) {
  int x = 7, *p = &x, *q = 0;
  unsigned char *a = (unsigned char *)&p, *b = (unsigned char *)&q;
  for (unsigned i = 0; i < sizeof p; i++) b[i] = a[i];
  return *q - 7;
}
