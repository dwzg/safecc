/* An element of an array reached by pointer arithmetic (C17 6.5.6p8),
   not by a subscript of the array: the index is not checked. */
int table[4];
int main(void) { return *(table + 1); }
