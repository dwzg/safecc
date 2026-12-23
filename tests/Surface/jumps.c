#define T(c) do { n++; if (!(c)) return n; } while (0)
/* goto into and out of loops and blocks, and lifetimes (C17 6.8.6.1,
   6.2.4p6, 6.8p3, 6.8.5p4). */
int into_while(int k) {
  int s = 0, i = 0;
  if (k) goto in;
  while (i < 5) { s += 10; in: s += i; i++; }
  return s;
}
int into_for(int k) {
  int s = 0, i = 7;
  if (k) goto in;
  for (i = 0; i < 9; i++) { s += 100; in: s++; if (i == 8) continue; s += 2; }
  return s;
}
int into_do(void) {
  int s = 0; goto in;
  do { s += 5; { in: s++; } } while (s < 13);
  return s;
}
int past_decl(int k) {
  int r = 0;
  goto l;
  { int a = 5; r = 100; l: a = k; r += a; if (r < 10) goto l; }
  return r;
}
int again(void) {
  int c = 0, sum = 0;
back:;
  { int a = 3; int b[2] = {c, 1}; a += c; sum += a * 10 + b[0] + b[1]; }
  if (++c < 3) goto back;
  return sum;
}
int nest(void) {
  int s = 0;
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) {
      if (j == 2) goto next;
      if (i == 3) goto out;
      s += 10 * i + j;
    }
  next: s += 100;
  }
out:
  return s;
}
int both(int k) {
  int s = 0;
  if (k == 1) goto a;
  if (k) { s = 1; b: s += 2; } else { a: s += 10; if (s < 25) goto b; }
  return s;
}
int sw(int k) {
  int s = 0;
  goto mid;
  switch (k) { case 1: s += 1; mid: s += 2; case 2: s += 4; break; default: s += 100; }
  return s;
}
int main(void) {
  int n = 0;
  T(into_while(0) == 60); T(into_while(1) == 50);
  T(into_for(0) == 9 * 101 + 16); T(into_for(1) == 1 + 2 + 101);
  T(into_do() == 13);
  T(past_decl(3) == 12);
  T(again() == 30 + 1 + 40 + 2 + 50 + 3);
  T(nest() == 1 + 100 + 21 + 100 + 41 + 100);
  T(both(0) == 12); T(both(2) == 3); T(both(1) == 12);
  T(sw(9) == 6);
  return 0;
}
