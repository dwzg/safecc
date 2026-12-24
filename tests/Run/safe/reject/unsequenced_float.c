/* The value of x is read for the compound assignment, unsequenced with the
   side effect of x++ (C17 6.5p2, 6.5.16.2p3): undefined, also where the core
   program first keeps the value of the right operand. */
int main(void) {
  double x = 1;
  x += x++;
  return x > 0;
}
