/* C17 6.5.4p4: a floating type is not converted to a pointer */
int main(void) { double d = 0; int *p = (int *)d; return p == 0; }
