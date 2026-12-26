/* A pointer to a const object is stored where the type it points to is
   not const (C17 6.7.3p6, 6.3.2.3p2). */
struct box { int *p; };
static const int c = 1;
static struct box b;
static const int *q = &c;
int main(void) {
  b.p = (int *)q;
  return *b.p;
}
