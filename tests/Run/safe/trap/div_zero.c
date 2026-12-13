static int quot(int a, int b) { return a / b; }
int main(void) {
  int d = 3;
  while (d >= 0) { if (quot(12, d) > 100) return 1; d--; }
  return 0;
}
