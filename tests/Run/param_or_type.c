/* A typedef name in the declaration of a parameter: a type where it stands
   behind a parenthesis, else the name of the parameter (C17 6.7.6.3p11). Each
   function is declared twice, so another reading is an error (6.7p4). */
typedef int T;
int f1(int (T));        int f1(int (*)(int));
int f2(int T);          int f2(int);
int f3(int (T[3]));     int f3(int (*)(int *));
int f4(int (*)(T));     int f4(int (int));
int f5(int (*T));       int f5(int *);
int f6(int ((T)));      int f6(int (*)(int));
int f7(int (*(T)));     int f7(int *(*)(int));
int f8(T);              int f8(int);
int f9(int (x), T (T)); int f9(int, int (*)(int));

static int twice(int x) { return 2 * x; }
static int first(int *a) { return a[0]; }
static int *where(int i) { static int a[3] = { 5, 6, 7 }; return a + i; }

int f1(int (*g)(T)) { return g(1); }
int f2(int T) { return T * 3; }
int f3(int (*g)(T[3])) { int a[3] = { 4 }; return g(a); }
int f4(int g(T)) { return g(4); }
int f5(int (*T)) { return *T; }
int f6(int (*g)(T)) { return g(6); }
int f7(int *(*g)(T)) { return *g(1); }
int f8(T x) { return x; }
int f9(int (x), T (g)(T)) { return x + g(2); }

int main(void) {
  int five = 5;
  /* 2 + 6 + 4 + 8 + 5 + 12 + 6 + 8 + 13 */
  return f1(twice) + f2(2) + f3(first) + f4(twice) + f5(&five) + f6(twice) + f7(where) + f8(8) + f9(9, twice);
}
