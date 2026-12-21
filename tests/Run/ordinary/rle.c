/* Run-length encoding of a byte buffer and its decoding, checked to give
   the original back. */
#include <stddef.h>

static size_t rle_encode(const unsigned char *in, size_t n, unsigned char *out) {
  size_t o = 0;
  for (size_t i = 0; i < n;) {
    unsigned char b = in[i];
    size_t run = 1;
    while (i + run < n && in[i + run] == b && run < 255) run++;
    out[o++] = (unsigned char)run;
    out[o++] = b;
    i += run;
  }
  return o;
}

static size_t rle_decode(const unsigned char *in, size_t n, unsigned char *out) {
  size_t o = 0;
  for (size_t i = 0; i + 1 < n; i += 2)
    for (unsigned k = 0; k < in[i]; k++) out[o++] = in[i + 1];
  return o;
}

int main(void) {
  unsigned char data[64];
  for (int i = 0; i < 64; i++) data[i] = (unsigned char)(i / 10 + (i % 17 == 0));
  unsigned char packed[128], unpacked[64];
  size_t p = rle_encode(data, sizeof data, packed);
  size_t u = rle_decode(packed, p, unpacked);
  if (u != sizeof data) return 1;
  for (size_t i = 0; i < u; i++)
    if (unpacked[i] != data[i]) return 2;
  return (int)p;
}
