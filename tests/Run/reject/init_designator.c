/* C17 6.7.9p6: an array designator beyond the bounds */
int main(void) { int a[2] = {[2] = 1}; return a[0]; }
