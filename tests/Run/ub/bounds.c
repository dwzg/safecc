/* C17 6.5.6p8: an element past the end of an array */
static int a[4];
static int get(int i) { return a[i]; }
int main(void) { return get(4); }
