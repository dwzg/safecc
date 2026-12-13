/* An array of automatic storage duration that a loop assigns only in part:
   the last element is read before it is assigned (C17 6.2.4p6,
   6.3.2.1p2), so the program is not in the profile. */
int main(void) {
    int a[4];
    for (int i = 0; i < 3; i++) a[i] = i;
    return a[3];
}
