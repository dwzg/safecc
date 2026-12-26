/* A goto that leaves a loop the check follows iteration by iteration: the
   check takes the loop as any other, so it does not know the elements of
   the array are assigned. */
/* zero: main: a */
/* status: 2 */
int main(void) {
    int a[3];
    for (int i = 0; i < 3; i++) {
        a[i] = i;
        if (i == 7) goto out;
    }
    return a[2];
out:
    return 0;
}
