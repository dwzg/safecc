/* Type qualifiers and static in the array declarator of a parameter
   (C17 6.7.6.2p1, 6.7.6.3p7). */
int sum(int n, const int a[static const 3]) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
int f(int a[const restrict static 2], int (*g)(int [volatile]), int m[static 2][3]);
int g1(int a[volatile]) { return a[0]; }
int f(int a[const 2], int (*g)(int *volatile), int (*m)[3]) { return a[1] + g(a) + m[1][2] + 8 * (sizeof a == sizeof(int *)); }
int h(int *a[const 2]) { return *a[1]; }
int main(void) {
  int a[3] = {1, 2, 3}, m[2][3] = {{0}, {0, 0, 7}}; int *pa[2] = {a, a + 2};
  return sum(3, a) + f(a, g1, m) + h(pa) + _Generic(&sum, int (*)(int, const int *): 10, default: 0);
}
