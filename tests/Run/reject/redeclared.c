/* C17 6.7p3: an identifier declared twice in a block */
int main(void) { int x = 1; long x = 2; return x != 0; }
