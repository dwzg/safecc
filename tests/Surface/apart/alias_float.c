/* An object of type float, read as an int (C17 6.5p7). The semantics has no
   effective types: it reads the bytes. */
int main(void) { float f = 1; return *(int *)&f == 0; }
