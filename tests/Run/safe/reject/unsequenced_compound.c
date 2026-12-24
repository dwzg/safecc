/* The left operand of += is read, unsequenced with the side effect in the
   argument, which is done before the call (C17 6.5p2, 6.5.16.2p3). */
static int f(int x) { return x; }
int main(void) {
  int i = 1;
  i += f(i++);
  return i;
}
