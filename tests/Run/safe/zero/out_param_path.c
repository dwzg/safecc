/* A function that returns on a path where it has not assigned the object
   a parameter points to is no out-parameter. The object is read unassigned, and is 0. */
/* zero: main: x */
/* status: 0 */
static void get(int *p, int c) {
    if (c)
        return;
    *p = 2;
}
int main(void) {
    int x;
    get(&x, 1);
    return x;
}
