/* A goto past the declaration of an array: the declaration is not reached, so nothing sets the array to 0, and its
   value is indeterminate all the same (C17 6.2.4p6). */
int main(void) {
    int n = 0;
    goto in;
    {
        int a[2];
    in:
        n = a[1];
        a[0] = n;
    }
    return n;
}
