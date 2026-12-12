/* C17 6.7.9p2: more initializers than the object has elements */
int main(void) { int a[2] = {1, 2, 3}; return a[0]; }
