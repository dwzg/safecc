/* With the run-time checks, the program ends with status 134 where the
   addition overflows (C17 6.5p5), after what it has written and before
   what it would have written next. */
#define THR (*(volatile unsigned char *)0x10000000)

int main(void) {
  int x = 2147483647;
  THR = 'a';
  THR = '\n';
  x = x + 1;
  THR = 'b';
  return x;
}
