/* C17 6.4.5p7: an attempt to modify a string literal */
int main(void) { char *p = "abc"; p[0] = 0; return 0; }
