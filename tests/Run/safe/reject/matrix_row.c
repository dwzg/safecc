/* A row of an array of arrays converted to a pointer (C17 6.3.2.1p3) that
   is passed on. */
static int m[2][3] = {{1, 2, 3}, {4, 5, 6}};
static int first(int *p) { return *p; }
int main(void) { return first(m[1]); }
