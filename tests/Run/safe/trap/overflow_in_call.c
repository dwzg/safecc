static int sq(int x) { return x * x; }
int main(void) {
  int s = 1;
  for (int i = 0; i < 40; i++) { s = sq(s) + s; }
  return s & 1;
}
