/* C17 6.5.4p4: a pointer is not converted to a floating type */
int main(void) { int x = 0; double d = (double)&x; return (int)d; }
