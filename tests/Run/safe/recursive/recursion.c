/* Recursion, mutual recursion and calls in every position of an expression. */
static int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
static int odd(unsigned n);
static int even(unsigned n) { if (n == 0) return 1; return odd(n - 1); }
static int odd(unsigned n) { if (n == 0) return 0; return even(n - 1); }
static long ack(long m, long n) {
  if (m == 0) return n + 1;
  if (n == 0) return ack(m - 1, 1);
  return ack(m - 1, ack(m, n - 1));
}
static void count(int n) { if (n > 0) count(n - 1); }
int main(void) {
  int a = fib(15);
  int b = even(10) + odd(7) * 2;
  long c = ack(2, 3);
  count(20);
  return (a == 610) + (b == 3) + (c == 9) + (fib(fib(5)) == 5);
}
