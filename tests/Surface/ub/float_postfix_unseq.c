/* the store of d++ is unsequenced with the read of d (6.5p2, 6.5.2.4p2) */
int main(void) {
  double d = 1;
  return (int)(d++ * d);
}
