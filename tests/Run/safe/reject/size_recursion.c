/* A recursion that passes the rest of an array: no constant holds for every call. */
static int sum(const int *p, int n) { return n < 2 ? p[0] : p[1] + sum(p + 1, n - 1); }
int main(void) { static const int a[4] = {1, 2, 3, 4}; return sum(a, 4); }
