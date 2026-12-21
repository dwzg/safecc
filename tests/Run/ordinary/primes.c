/* The sieve of Eratosthenes, trial division, and the sum of the primes
   below a bound. */
#include <stdbool.h>

#define LIMIT 1000

static bool composite[LIMIT];

static int sieve(void) {
  int count = 0;
  for (int i = 2; i < LIMIT; i++) {
    if (composite[i]) continue;
    count++;
    for (int j = i * i; j < LIMIT; j += i) composite[j] = true;
  }
  return count;
}

static bool is_prime(int n) {
  if (n < 2) return false;
  for (int d = 2; d * d <= n; d++)
    if (n % d == 0) return false;
  return true;
}

int main(void) {
  int count = sieve();
  long sum = 0;
  for (int i = 2; i < LIMIT; i++) {
    if (is_prime(i) != !composite[i]) return 1;
    if (!composite[i]) sum += i;
  }
  if (count != 168) return 2;
  return (int)(sum % 256);
}
