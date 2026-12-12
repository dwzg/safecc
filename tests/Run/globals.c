/* Objects with static storage duration (C17 6.2.4p3): constant
   initializers and address constants (6.6p7, p9), read-only objects, and
   objects that functions share. */
#include <stddef.h>
#include <stdint.h>

struct shape { const char *name; int sides; int (*area)(int); struct shape *bigger; };

static int square(int s) { return s * s; }
static int triangle(int s) { return s * s / 2; }
static int line(int s) { return 0 * s; }

extern struct shape shapes[];
static struct shape *smallest = &shapes[0];
struct shape shapes[] = {
  {"line", 2, line, &shapes[1]},
  {"triangle", 3, triangle, shapes + 2},
  {.name = "square", .area = square, .sides = 4},
};
static const int count = sizeof shapes / sizeof shapes[0];

static int matrix[3][3] = {{1, 2, 3}, {4, 5, 6}, {7, 8, 9}};
static int *diagonal[3] = {&matrix[0][0], &matrix[1][1], &matrix[2][2]};
static int (*rows)[3] = matrix + 1;
static const char *greeting = "hello" + 1;
static char buffer[10];
static char *cursor = buffer + sizeof buffer - 1;
static char *end = &buffer[10];                 /* one past the last element */
static const unsigned char bytes[] = {0xde, 0xad, 0xbe, 0xef};
static uint32_t word = 0xdeadbeef;
static int zero;
static int *null;
static void *vp = &zero;
static uintptr_t fixed = (uintptr_t)0x1000 + 8;
static const ptrdiff_t span = sizeof matrix / sizeof(int) - 1;
static short negative = -32768;
static _Bool truth = 5;
enum { K = 3 };
static int sized[K * 2 + 1] = {[K * 2] = K};
static int ternary = K > 2 ? K << 4 : -1;

static int walk(struct shape *s, int side) { int t = 0; for (; s; s = s->bigger) t = t * 7 + s->area(side) + s->sides; return t; }
static void put(char c) { *--cursor = c; }

int main(void) {
  uint32_t x = 0;
  x = x * 31 + walk(smallest, 6); x = x * 31 + count; x = x * 31 + shapes[2].name[1];
  x = x * 31 + (shapes[1].bigger == &shapes[2]); x = x * 31 + (shapes[2].bigger == NULL);
  x = x * 31 + *diagonal[0] + *diagonal[1] * 10 + *diagonal[2] * 100;
  *diagonal[1] = 50; x = x * 31 + matrix[1][1] + rows[0][1] + rows[1][2] + (*rows)[0];
  x = x * 31 + greeting[0] + greeting[3];
  put('a'); put('b'); put('c'); x = x * 31 + cursor[0] + cursor[2] * 2 + (end - cursor) + (cursor - buffer);
  x = x * 31 + bytes[0] + bytes[3]; x ^= word;
  x = x * 31 + zero + (null == 0) + (vp == &zero) + (fixed == 0x1008) + span + negative + truth;
  x = x * 31 + sizeof sized / sizeof sized[0] + sized[6] + sized[0] + ternary;
  zero = 9; x = x * 31 + *(int *)vp;
  return x % 251;
}
