/* C17 6.5p5: an overflow in the value of an object that a block declares with
   extern. */
int main(void) { extern int big; return big + 1; }
int big = 2147483647;
