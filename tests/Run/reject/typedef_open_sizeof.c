typedef int ints[]; int main(void) { return sizeof(ints) == 0; } /* C17 6.5.3.4p1: not of an incomplete type */
