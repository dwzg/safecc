/* The program of the overview (paper/sections/overview.tex). */
struct dev { unsigned mode : 3; unsigned ready : 1; int count; };
struct dev d0;
int step(struct dev *p, int k) {
  switch (k) {
  case 0: p->ready = 1; break;
  case 1: p->mode = p->mode + 3; break;
  default: p->count += k;
  }
  return p->mode + p->ready;
}
int main(void) {
  int s = step(&d0, 0);
  s += step(&d0, 1);
  s += step(&d0, 40);
  return s + d0.count;
}
