/* An object of type int, read as a short (C17 6.5p7). */
int main(void) { int x = 1; return *(short *)&x - 1; }
