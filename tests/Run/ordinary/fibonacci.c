/* Fibonacci numbers three ways: naive recursion, memoization in a static
   table, and iteration with 64-bit integers. */
#include <stdint.h>

static int fib_rec(int n) { return n < 2 ? n : fib_rec(n - 1) + fib_rec(n - 2); }

static uint64_t memo[94];

static uint64_t fib_memo(int n) {
  if (n < 2) return (uint64_t)n;
  if (memo[n] != 0) return memo[n];
  return memo[n] = fib_memo(n - 1) + fib_memo(n - 2);
}

static uint64_t fib_iter(int n) {
  uint64_t a = 0, b = 1;
  for (int i = 0; i < n; i++) {
    uint64_t t = a + b;
    a = b;
    b = t;
  }
  return a;
}

int main(void) {
  if (fib_rec(20) != 6765) return 1;
  if (fib_memo(90) != fib_iter(90)) return 2;
  if (fib_iter(90) != 2880067194370816120u) return 3;
  return (int)(fib_iter(50) % 256);
}
