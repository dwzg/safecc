/* A union of an int and its bytes: the bytes of the int are not integer
   objects of it, so the profile has no such union (C17 6.2.6.1p4). */
union u { int i; unsigned char c[4]; };
int main(void) { union u v; v.i = 1; return v.c[0]; }
