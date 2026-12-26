/* An array of automatic storage duration that a loop assigns only in part:
   the last element is read before it is assigned. Its value is unspecified
   (C17 6.2.4p6, 3.19.2), and here it is 0. */
/* zero: main: a */
/* status: 0 */
int main(void) {
    int a[4];
    for (int i = 0; i < 3; i++) a[i] = i;
    return a[3];
}
