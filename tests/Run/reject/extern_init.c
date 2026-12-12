/* C17 6.7.9p5: a declaration in a block with extern has no initializer */
int main(void) { extern int x = 1; return x; }
