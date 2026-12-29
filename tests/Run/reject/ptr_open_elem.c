int main(void) { long a[2] = { 0 }; int (*p)[] = &a; return 0; } /* C17 6.5.16.1p1, 6.7.6.2p6: the element types are not compatible */
