/* Longer computations: sorting, a sieve, matrices, a pseudo-random
   generator, recursion, and a small stack machine. */
#include <stdint.h>
#include <stddef.h>

static uint32_t state = 12345;
static uint32_t rnd(void) { state ^= state << 13; state ^= state >> 17; state ^= state << 5; return state; }

static void sort(int *a, int lo, int hi) {
  if (lo >= hi) return;
  int pivot = a[(lo + hi) / 2], i = lo, j = hi;
  while (i <= j) {
    while (a[i] < pivot) i++;
    while (a[j] > pivot) j--;
    if (i <= j) { int t = a[i]; a[i] = a[j]; a[j] = t; i++; j--; }
  }
  sort(a, lo, j); sort(a, i, hi);
}

static int primes(int n) {
  static unsigned char composite[2000];
  int count = 0;
  for (int i = 2; i < n; i++) {
    if (composite[i]) continue;
    count++;
    for (int j = i * i; j < n; j += i) composite[j] = 1;
  }
  return count;
}

typedef struct { int m[3][3]; } matrix;
static matrix mul(matrix a, matrix b) {
  matrix c;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      int s = 0;
      for (int k = 0; k < 3; k++) s += a.m[i][k] * b.m[k][j];
      c.m[i][j] = s % 1000;
    }
  return c;
}
static matrix power(matrix a, unsigned n) {
  matrix r = {{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}};
  while (n) { if (n & 1) r = mul(r, a); a = mul(a, a); n >>= 1; }
  return r;
}

static int ackermann(int m, int n) {
  if (m == 0) return n + 1;
  if (n == 0) return ackermann(m - 1, 1);
  return ackermann(m - 1, ackermann(m, n - 1));
}

static int hanoi(int n, int from, int to, int via, int *moves) {
  if (n == 0) return 0;
  int a = hanoi(n - 1, from, via, to, moves);
  moves[from * 3 + to]++;
  return a + 1 + hanoi(n - 1, via, to, from, moves);
}

enum op { PUSH, ADD, DUP, OVER, SWAP, DEC, JNZ, HALT };
struct insn { enum op op; int arg; };
static int run(const struct insn *code) {
  int stack[16], sp = 0, pc = 0;
  for (;;) {
    struct insn i = code[pc++];
    switch (i.op) {
    case PUSH: stack[sp++] = i.arg; break;
    case ADD: sp--; stack[sp - 1] += stack[sp]; break;
    case DUP: stack[sp] = stack[sp - 1]; sp++; break;
    case OVER: stack[sp] = stack[sp - 2]; sp++; break;
    case SWAP: { int t = stack[sp - 1]; stack[sp - 1] = stack[sp - 2]; stack[sp - 2] = t; break; }
    case DEC: stack[sp - 1]--; break;
    case JNZ: if (stack[--sp]) pc = i.arg; break;
    case HALT: return stack[sp - 1];
    }
  }
}

int main(void) {
  uint32_t x = 0;
  int a[64];
  for (int i = 0; i < 64; i++) a[i] = (int)(rnd() % 1000) - 500;
  sort(a, 0, 63);
  for (int i = 1; i < 64; i++) if (a[i - 1] > a[i]) return 1;
  x = x * 31 + (uint32_t)a[0]; x = x * 31 + (uint32_t)a[31]; x = x * 31 + (uint32_t)a[63];
  x = x * 31 + primes(2000);
  matrix f = {{{1, 1, 0}, {1, 0, 0}, {0, 0, 1}}};
  matrix p = power(f, 30);
  x = x * 31 + p.m[0][1] + p.m[2][2];
  x = x * 31 + ackermann(2, 3);
  int moves[9] = {0};
  x = x * 31 + hanoi(7, 0, 2, 1, moves); x = x * 31 + moves[2] + moves[3] * 2;
  /* the sum of 1 to 10, with the stack: sum n */
  static const struct insn sum[] = {
    {PUSH, 0}, {PUSH, 10},
    {DUP, 0}, {JNZ, 6}, {ADD, 0}, {HALT, 0},                             /* 2: while n != 0 */
    {SWAP, 0}, {OVER, 0}, {ADD, 0}, {SWAP, 0}, {DEC, 0}, {PUSH, 1}, {JNZ, 2}
  };
  x = x * 31 + run(sum);
  return x % 251;
}
