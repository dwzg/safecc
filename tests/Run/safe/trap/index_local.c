/* An index outside an array of automatic storage duration (C17 6.5.2.1p2,
   6.5.6p8): the checked index ends the program before the store. */
static int fill(int n) {
    int a[4] = {0};
    for (int i = 0; i < n; i++) a[i] = i;
    return a[3];
}

int main(void) { return fill(4) + fill(5); }
