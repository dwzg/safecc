/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
int f(int a[const], int (*const g)(int), char *const p); int f(int *a, int (*g)(int), char *p) { return a[0] + g(1) + *p; } int k(int x) { return x; } int main(void) { int a[1] = { 5 }; char c = 6; return f(a, k, &c); }
