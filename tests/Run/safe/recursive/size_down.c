/* A recursion that passes an array on as it is (C17 6.5.2.2p11): the call from outside says
   how many elements it has. */
static int down(const int *p, int i) { return i < 0 ? 0 : p[i] + down(p, i - 1); }
static int even(const int *p, int i);
static int odd(const int *p, int i) { return i < 0 ? 0 : 2 * p[i] + even(p, i - 1); }
static int even(const int *p, int i) { return i < 0 ? 0 : p[i] + odd(p, i - 1); }
int main(void) { int a[5] = {1, 2, 3, 4, 5}; return down(a, 4) + even(a, 4); }
