/* A function that reads the object a parameter points to before it
   assigns it is no out-parameter. The object is read unassigned, and is 0. */
/* zero: main: x */
/* status: 1 */
static void inc(int *p) { *p = *p + 1; }
int main(void) {
    int x;
    inc(&x);
    return x;
}
