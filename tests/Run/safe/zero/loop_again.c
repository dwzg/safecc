/* A declaration that is reached again: the value is indeterminate each time (C17 6.2.4p6), so the array is set to 0
   again and does not keep what the last iteration stored. The same through a goto backwards. */
/* zero: main: a */
/* zero: main: b */
/* status: 53 */
int main(void) {
    int n = 0, k = 0;
    for (int i = 0; i < 5; i++) {
        int a[3];
        n += a[i % 3] == 0;
        a[i % 3] = 100;
    }
again:;
    int b[2];
    n += b[k % 2] + 16;
    b[0] = 7;
    b[1] = 7;
    if (++k < 3) goto again;
    return n;
}
