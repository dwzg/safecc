/* The scalar a[0] is stored to by the initializer, a full expression, and then
   initialized with its value (C17 6.7.9p11, p19, 6.8p4). The semantics takes
   the initialization by an element of a list for an assignment, whose store is
   unsequenced with it (6.5.16p3). */
int main(void) { int a[1] = {a[0] = 3}; return a[0] - 3; }
