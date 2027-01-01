/* Storage-class specifiers behind other specifiers (C17 6.7.2p2; 6.11.5 calls it obsolescent). */
const static int table[] = { 3, 0xFEFEFEFE };
int typedef word;
struct point { int x, y; } static origin = { 4, 5 };
int extern later;
enum color { RED, GREEN } static tint = GREEN;

static int count(void) {
  int static n;                       /* kept from call to call */
  const static int step[2] = { 2, 3 };
  struct pair { int a; } static p = { 1 };
  n += step[p.a];
  return n;
}

static int shadow(void) {
  int typedef word_;
  unsigned static long big = 7;
  word_ x = (word_)big;
  { int extern later; x += later; }
  for (int register i = 0; i < 2; i++) x++;
  return x;
}

word later = 6;

int main(void) {
  word s = 0;
  count(); count();
  s += count();                       /* 9 */
  s += table[0] + (table[1] == -16843010); /* 4 */
  s += origin.x + origin.y + tint;    /* 10 */
  s += shadow();                      /* 15 */
  return s + 4;
}
