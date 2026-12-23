/* m[0] has two elements, and 6.5.6p8 is about the array the pointer points
   into (C17, and J.2: "an array subscript is out of range, even if an object
   is apparently accessible with the given subscript"). The semantics bounds a
   pointer by the whole object. */
int m[2][2];
int main(void) { return m[0][2]; }
