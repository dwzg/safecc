/* C17 6.3.2.1p2: the value of an uninitialized automatic object */
int main(void) { int x; return x == 0; }
