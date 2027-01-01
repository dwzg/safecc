/* Types of functions without a prototype (C17 6.7.6.3p14) in a parameter that is declared as a function (6.7.6.3p8),
   in the return type of a function, and in a comparison of pointers to compatible types (6.5.9p2). */
int one() { return 1; }
int two() { return 2; }
int apply(int f()) { return f(); }
int (*pick(int i))() { return i ? one : two; }
int (*first())() { return one; }

int main() {
  int (*p)() = one;
  int (*q)(void) = one;
  return apply(two) * 10 + pick(0)() * 5 + pick(1)() * 7 + first()() * 4 + (p == q);   /* 42 */
}
