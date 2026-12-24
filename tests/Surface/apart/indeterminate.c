/* C17 6.2.6.1p5, 3.19.3: b is not an object of automatic storage duration that
   could have been declared register, so its bytes have unspecified values, no
   trap representations. Whatever they are, the result is 0. */
int main(void) { int b[2]; unsigned char *p = (unsigned char *)b; return p[0] & 0; }
