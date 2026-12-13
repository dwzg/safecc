/* An index one past the last element of an array (C17 6.5.2.1p2,
   6.5.6p8): the checked index ends the program. */
int a[4];
int main(void) {
    int s = 0;
    for (int i = 0; i <= 4; i++) s += a[i];
    return s;
}
