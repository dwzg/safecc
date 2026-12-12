/* C17 6.5.6p9: the difference of pointers into different arrays */
static int a[2], b[2];
int main(void) { return (int)(&a[1] - &b[0]); }
