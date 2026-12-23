#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Scopes, linkage and storage duration (C17 6.2.1, 6.2.2, 6.2.4). */
int x = 1; static int count(void) { static int k = 10; return k++; }
enum { A, B = 5, C }; typedef int T1;
int rec(int d) { int loc = d; static int deep; if (d) { rec(d - 1); } else deep = 0; deep += loc; return deep; }
int shadow(int x) { { int x = 3; x++; if (x != 4) return -1; } return x; }
int main(void) {
  int n = 0;
  T(x == 1); int x = 2; T(x == 2); { int x = (x = 3, x); T(x == 3); } T(x == 2);
  T(count() == 10 && count() == 11); T(rec(4) == 10 && rec(2) == 3); T(shadow(7) == 7);
  { enum { A = 40, D }; T(A + D == 81); } T(A == 0 && C == 6);
  { char T1 = 3; T(sizeof T1 == 1); } T(sizeof(T1) == 4);
  struct s { int a; }; { struct s { char c; }; T(sizeof(struct s) == 1); struct s v = {1}; T(v.c == 1); } T(sizeof(struct s) == 4);
  for (int x = 0; x < 1; x++) { int x = 9; T(x == 9); } T(x == 2);
  int i = 0; { int i = 5; i++; } T(i == 0); if (x) { int x = 0; if (!x) i = 1; } T(i == 1);
  { static int z[3]; z[1]++; T(z[0] == 0 && z[1] == 1); }
  { struct s { long long q; }; struct s *p = 0; T(p == 0); T(sizeof *p == 8); }
  return 0;
}
