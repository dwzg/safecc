/* Fewer elements than `static` asks for (C17 6.7.6.3p7), although the function reads
   none that is missing. */
static int first(const int a[static 4]) { return a[0]; }
int main(void) { int x[3] = {1, 2, 3}; return first(x); }
