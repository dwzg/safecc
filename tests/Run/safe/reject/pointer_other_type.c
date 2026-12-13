/* The address of an object converted to a pointer to another type
   (C17 6.3.2.3p7, 6.5p7). */
static int f(unsigned char *p) { return *p; }
int main(void) { int x = 1; return f((unsigned char *)&x); }
