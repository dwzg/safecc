/* A pointer that moves is assigned the address of an object that ends its
   lifetime before it (C17 6.2.4p2). */
int main(void) {
  static int g[2];
  int *p = g;
  { int a[2] = {1, 2}; p = a; p++; }
  return *p;
}
