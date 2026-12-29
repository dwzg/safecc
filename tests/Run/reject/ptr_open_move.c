int main(void) { int a[2] = { 0 }; int (*p)[] = &a; p = p + 1; return 0; } /* C17 6.5.6p2: a pointer to a complete object type */
