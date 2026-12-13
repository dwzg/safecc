/* The address of a const object, converted to a pointer to a type that
   is not const: the function would assign the object (C17 6.7.3p6). */
static const int c = 1;
static void set(int *p, int v) { *p = v; }
int main(void) { set((int *)&c, 2); return c; }
