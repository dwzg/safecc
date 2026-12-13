/* An element of an array reached by pointer arithmetic (C17 6.5.6p8)
   with an index that is not a constant, not by a subscript of the array:
   the index is not checked. */
int table[4];
int main(void) { int i = 1; return *(table + i); }
