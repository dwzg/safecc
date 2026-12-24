/* i is read to find the element and modified by the right operand, with no
   sequence point between them (C17 6.5p2). */
int main(void) {
  double a[3] = {1, 2, 3};
  int i = 0;
  a[i] *= i++;
  return a[1] > 0;
}
