/* C17 6.5.16p2: assignment to an array */
int main(void) { int a[2], b[2] = {1, 2}; a = b; return a[0]; }
