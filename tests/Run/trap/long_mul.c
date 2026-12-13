/* Signed overflow of a product of longs (C17 6.5p5). */
long big = (long)(~0ul >> 1);
long two = 2;
int main(void) { long y = big * two; return (int)(y & 1); }
