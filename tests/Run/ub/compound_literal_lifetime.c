/* C17 6.5.2.5p5, 6.2.4p2: the object of a compound literal lives as long as
   the block around it */
int main(void) {
  int *p;
  for (int i = 0; i < 2; i++) {
    int *q = (int[]){ i, i + 1 };
    if (i == 1) return *p;
    p = q;
  }
  return 0;
}
