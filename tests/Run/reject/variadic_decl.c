/* C17 6.7p4, 6.7.6.3p15: types that differ in the ellipsis are not compatible */
int f(int n, ...);
int f(int n) { return n; }
int main(void) { return f(1); }
