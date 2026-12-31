/* op=, ++ and -- on volatile pointers (C17 6.5.6p8, 6.5.2.4p2, 6.5.16.2p3), and on volatile
   integers with an operand of a floating type (6.3.1.8, 6.3.1.4p1): the object is read once
   and stored once, also where the lvalue has a side effect or calls a function. */
static int data[6] = { 1, 2, 3, 4, 5, 6 };
static int *volatile head = data;
typedef const char *volatile cursor;
struct ring { int *volatile put; int *volatile get; volatile unsigned count; } rings[2] = { { data, data, 0 }, { data, data, 0 } };
static int calls;
static struct ring *pick(int i) { calls++; return &rings[i]; }
static int push(struct ring *r, int v) { *r->put++ = v; r->count++; return 1; }
static int pop(struct ring *r) { r->count--; return *r->get++; }
static int length(const char *s) { cursor p = s; while (*p) p++; return (int)(p - s); }
int main(void) {
  int r = 0, i = 0;
  r += *head++;                                   /* 1 */
  r += *++head;                                   /* 3 -> 4 */
  head -= 1; r += *head--;                        /* 2 -> 6 */
  r += head == data;                              /* 7 */
  pick(1)->put += 2; rings[i++].get += pick(0)->put == data;
  r += (int)(rings[1].put - data) + (int)(rings[0].get - data);   /* 3 -> 10 */
  r += calls + i;                                 /* 3 -> 13 */
  struct ring q; int cells[4]; q.put = cells; q.get = cells; q.count = 0;
  push(&q, 7); push(&q, 8);
  r += pop(&q); r += (int)q.count;                 /* 7 + 1 -> 21 */
  r += length("volatile");                        /* 8 -> 29 */
  volatile int level = 10; volatile unsigned char part[2];
  part[0] = 100; part[1] = 200;
  level *= 1.25; r += level;                      /* 12 -> 41 */
  part[i--] /= 2.5f; part[i] -= 0.5;              /* 80, 99 */
  r += part[1] == 80 && part[0] == 99;            /* 42 */
  return r;
}
