/* A side effect on an object unsequenced with a read of it (C17 6.5p2):
   undefined, so not in the profile, though the semantics evaluates the
   operands from left to right and gives it a meaning. */
int main(void) {
  int a[3] = {0, 0, 0};
  int i = 0;
  a[i] = i++;
  return a[0] + i;
}
