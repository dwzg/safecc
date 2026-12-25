/* A loop whose body assigns its counter: the check does not follow such a
   loop iteration by iteration, so it does not see that the array is
   assigned before it is read (C17 6.2.4p6). It is, so setting it to 0 changes nothing. */
/* zero: main: a */
/* status: 3 */
int main(void) {
    int a[4];
    for (int i = 0; i < 4; i++) { a[i] = i; i = i + 0; }
    return a[3];
}
