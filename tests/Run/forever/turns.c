/* The main of a program for a machine without an operating system (C17
   5.1.2.1): a loop with calls, continue and an inner loop, after some
   initialization. It must not end. */
struct queue { unsigned char data[8]; unsigned head, tail; };
static struct queue q;
static unsigned ticks, sum;

static void put(unsigned char x) {
  if (q.head - q.tail < 8) q.data[q.head++ % 8] = x;
}
static int get(void) {
  return q.head == q.tail ? -1 : q.data[q.tail++ % 8];
}

int main(void) {
  for (int i = 0; i < 3; i++) put((unsigned char)i);
  for (;;) {
    ticks++;
    if (ticks % 5 == 0) continue;
    put((unsigned char)ticks);
    for (int x = get(); x >= 0; x = get()) sum += (unsigned)x;
    if (q.head - q.tail > 8) return 1;           /* never */
  }
}
