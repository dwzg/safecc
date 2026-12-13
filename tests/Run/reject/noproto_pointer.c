/* C17 6.5.16.1p1, 6.7.6.3p15: pointers to incompatible function types */
int h(char c) { return c; } int (*fp)() = h;
int main(void) { return 0; }
