/* An object assigned only in the body of a loop (C17 6.2.4p6): the check
   follows the loop iteration by iteration (6.8.5.3p1), so it knows the
   body runs and x is assigned before it is read (6.3.2.1p2). */
int main(void) {
  int x;
  for (int i = 0; i < 3; i++) x = i;
  return x;
}
