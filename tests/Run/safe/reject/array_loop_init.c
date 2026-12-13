/* An array of automatic storage duration assigned by a loop: the check
   does not see that the loop assigns every element (C17 6.2.4p6). With an
   initialiser, `int a[4] = {0};`, the program is in the profile. */
int main(void) {
    int a[4];
    for (int i = 0; i < 4; i++) a[i] = i;
    return a[3];
}
