/* An array of automatic storage duration assigned by a loop (C17 6.2.4p6,
   6.8.5.3p1): the check follows the loop iteration by iteration, with the
   counter's value known in each, and so sees that every element is
   assigned before it is read. */
int main(void) {
    int a[4];
    for (int i = 0; i < 4; i++) a[i] = i;
    return a[3];
}
