/* C17 6.7.6.2p1: static only in the outermost array type of a parameter */
void f(int (*a)[static 3]);
int main(void) { return 0; }
