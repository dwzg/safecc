#define T(c) do { n++; if (!(c)) return n; } while (0)
/* switch (C17 6.8.4.2): fall-through, declarations before the first label,
   labels in nested statements, conversion of the labels. */
int f(int k) {
  int r = 0;
  switch (k) {
    int t;                 /* no initializer is run */
  case 1: t = 5; r += t;
  case 2: t = 7; r += t * 10; break;
  default: r = 1000;
  case 3: { int u = 2; r += u; t = 1; }
  case 4: r += 3;
  }
  return r;
}
int duff(int c) {
  int s = 0, i = (c + 3) / 4;
  switch (c % 4) { case 0: do { s++; case 3: s++; case 2: s++; case 1: s++; } while (--i > 0); }
  return s;
}
int conv(unsigned u) { switch (u) { case -1: return 1; case 0xffffffffull + 3: return 2; default: return 3; } }
int cc(unsigned char c) { switch (c) { case 255: return 1; case 'a': return 2; default: return 0; } }
int nested(int a, int b) {
  int r = 0;
  switch (a) {
  case 0: switch (b) { case 0: r = 1; break; case 1: r = 2; default: r += 10; } r += 100; break;
  case 1: for (int i = 0; ; i++) { if (i == 3) break; if (i == 1) continue; r += i + 1; } r += 1000;
  }
  return r;
}
int lone(int k) { int r = 1; switch (k) case 3: r = 9; return r; }
int inif(int k) { int r = 0; switch (k) { if (r) { case 1: r = 5; } else { case 2: r += 6; } r++; } return r; }
int inloop(int k) { int r = 0; switch (k) { while (r < 9) { r += 2; case 1: r += 3; if (r == 8) break; } r += 50; } return r; }
int ll(long long k) { switch (k) { case 1ll << 40: return 1; case 0: return 2; } return 3; }
int main(void) {
  int n = 0;
  T(f(1) == 75); T(f(2) == 70); T(f(3) == 5); T(f(4) == 3); T(f(9) == 1005);
  T(duff(1) == 1); T(duff(4) == 4); T(duff(11) == 11);
  T(conv(4294967295u) == 1); T(conv(2) == 2); T(conv(3) == 3);
  T(cc(255) == 1); T(cc('a') == 2); T(cc(1) == 0);
  T(nested(0, 0) == 101); T(nested(0, 1) == 112); T(nested(0, 5) == 110); T(nested(1, 0) == 1004); T(nested(2, 0) == 0);
  T(lone(3) == 9); T(lone(4) == 1);
  T(inif(1) == 6); T(inif(2) == 7); T(inif(3) == 0);
  T(inloop(1) == 58);
  T(ll(1099511627776ll) == 1); T(ll(0) == 2); T(ll(4294967296ll) == 3);
  return 0;
}
