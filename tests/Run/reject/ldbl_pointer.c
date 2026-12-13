/* C17 6.5.4p4: a pointer is not converted to a floating type. */
int main(void) { int i = 0; return (long double)&i != 0; }
