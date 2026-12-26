/* Stored pointers compared by < (C17 6.5.8p5): the check does not know
   that they point into one array. */
static int a[2], *p = &a[0], *q = &a[1];
int main(void) { return p < q; }
