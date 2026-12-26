/* A function whose parameter has a count (__counted_by) is not stored: a
   call through the pointer could not check the count. */
static int first(const int *__counted_by(n) p, int n) { return n > 0 ? p[0] : 0; }
static int (*const table[1])(const int *, int) = {first};
int main(void) { int a[2] = {1, 2}; return table[0](a, 3); }
