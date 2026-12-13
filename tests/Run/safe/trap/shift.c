int main(void) {
  unsigned x = 1;
  for (int i = 0; i < 40; i++) x = (1u << i) | x;
  return (int)(x & 1);
}
