/* Bit manipulation: population count, parity, bit reversal, the next
   power of two and the lowest set bit. */
#include <stdint.h>

static int popcount(uint32_t x) {
  int n = 0;
  while (x) {
    x &= x - 1;
    n++;
  }
  return n;
}

static int parity(uint32_t x) {
  x ^= x >> 16;
  x ^= x >> 8;
  x ^= x >> 4;
  x ^= x >> 2;
  x ^= x >> 1;
  return (int)(x & 1);
}

static uint32_t reverse_bits(uint32_t x) {
  uint32_t r = 0;
  for (int i = 0; i < 32; i++) {
    r = (r << 1) | (x & 1);
    x >>= 1;
  }
  return r;
}

static uint32_t next_pow2(uint32_t x) {
  if (x == 0) return 1;
  x--;
  x |= x >> 1;
  x |= x >> 2;
  x |= x >> 4;
  x |= x >> 8;
  x |= x >> 16;
  return x + 1;
}

static int lowest_bit(uint32_t x) {
  if (x == 0) return -1;
  int i = 0;
  while (!(x & 1u)) { x >>= 1; i++; }
  return i;
}

int main(void) {
  if (popcount(0xF0F0F0F0u) != 16) return 1;
  if (parity(7) != 1 || parity(0x81) != 0) return 2;
  if (reverse_bits(1) != 0x80000000u) return 3;
  if (next_pow2(1000) != 1024) return 4;
  return lowest_bit(0x50) + popcount(reverse_bits(0x12345678u)) * 3;
}
