/* C17 6.7.3p6: a const compound literal outside a function, modified through a
   pointer that is not to const. */
const int *p = (const int[]){ 1, 2 };
int main(void) { *(int *)p = 3; return p[0]; }
