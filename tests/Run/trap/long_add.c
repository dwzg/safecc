/* Signed overflow of long, which has the width of a register on both targets (C17 6.5p5). */
long big = (long)(~0ul >> 1);
int main(void) { long y = big + 1; return (int)(y & 1); }
