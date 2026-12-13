/* An array converted to a pointer to its first element (C17 6.3.2.1p3)
   that is passed on. */
int a[3];
static int first(int *p) { return *p; }
int main(void) { return first(a); }
