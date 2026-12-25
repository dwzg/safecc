/* A member of a member of the value of a call (C17 6.5.2.3p3, 6.2.4p8). */
struct in { int x, y; };
struct out { struct in in; int a[3]; struct { struct in v[2]; } deep; };

static struct out mk(int i) {
  struct out r = {{i, i + 1}, {i, 2, i * 2}, {{{1, 2}, {3, i}}}};
  return r;
}

int main(void) { return mk(4).in.y * 10 + mk(3).a[mk(1).in.y] + mk(9).deep.v[1].y; }
