/* CRC-32 (the polynomial of IEEE 802.3, reflected), with a table built at
   run time, of the check string "123456789". */
#include <stdint.h>

static uint32_t table[256];

static void crc_init(void) {
  for (uint32_t i = 0; i < 256; i++) {
    uint32_t c = i;
    for (int k = 0; k < 8; k++)
      c = (c & 1) ? 0xEDB88320u ^ (c >> 1) : c >> 1;
    table[i] = c;
  }
}

static uint32_t crc32(const unsigned char *p, int n) {
  uint32_t c = 0xFFFFFFFFu;
  for (int i = 0; i < n; i++)
    c = table[(c ^ p[i]) & 0xFF] ^ (c >> 8);
  return c ^ 0xFFFFFFFFu;
}

int main(void) {
  const unsigned char msg[] = "123456789";
  crc_init();
  uint32_t c = crc32(msg, 9);
  if (c != 0xCBF43926u) return 1;
  return (int)(c >> 24);
}
