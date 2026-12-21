/* A ring buffer of bytes, as in a device driver: put, get, and how full
   it is; a producer and a consumer take turns. */
#include <stdbool.h>
#include <stdint.h>

#define CAP 8

struct ring {
  uint8_t data[CAP];
  unsigned head, tail, count;
};

static void ring_init(struct ring *r) { r->head = r->tail = r->count = 0; }
static bool ring_full(const struct ring *r) { return r->count == CAP; }
static bool ring_empty(const struct ring *r) { return r->count == 0; }

static bool ring_put(struct ring *r, uint8_t b) {
  if (ring_full(r)) return false;
  r->data[r->head] = b;
  r->head = (r->head + 1) % CAP;
  r->count++;
  return true;
}

static bool ring_get(struct ring *r, uint8_t *out) {
  if (ring_empty(r)) return false;
  *out = r->data[r->tail];
  r->tail = (r->tail + 1) % CAP;
  r->count--;
  return true;
}

int main(void) {
  struct ring r;
  ring_init(&r);
  unsigned produced = 0, consumed = 0, dropped = 0, check = 0;
  for (int round = 0; round < 20; round++) {
    for (int k = 0; k < round % 5 + 1; k++) {
      if (ring_put(&r, (uint8_t)(produced * 7 + 3))) produced++;
      else dropped++;
    }
    for (int k = 0; k < 2; k++) {
      uint8_t b;
      if (ring_get(&r, &b)) { consumed++; check = check * 31 + b; }
    }
  }
  return (int)((produced + consumed + dropped + check % 97) % 256);
}
