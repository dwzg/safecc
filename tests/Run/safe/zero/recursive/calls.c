/* Each call has its own object (C17 6.2.4p7), and each is set to 0, whatever the stack holds from calls before. */
/* zero: f: a */
/* status: 42 */
static int f(int n) {
    int a[4];
    int s = a[n & 3];
    a[0] = a[1] = a[2] = a[3] = 1000 + n;
    if (n > 0) s += f(n - 1);
    return s + (a[n & 3] == 1000 + n);
}
int main(void) { return f(20) + f(20); }
