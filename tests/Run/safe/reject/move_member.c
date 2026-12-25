/* A pointer that moves over an array that another pointer leads to. */
struct s { int n; int v[4]; };
static int total(struct s *s) {
  int t = 0;
  for (int *p = s->v; p < s->v + 4; p++) t += *p;
  return t;
}
int main(void) { struct s x = {4, {1, 2, 3, 4}}; return total(&x); }
