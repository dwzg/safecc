/* C17 6.5.2.2p6: an int * for a parameter of type void *, which without a
   prototype is not converted */
int first(p) void *p; { return *(int *)p; }
int main(void) { int a[2] = { 3, 4 }; return first(a); }
