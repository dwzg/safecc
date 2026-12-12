/* C17 6.7.10p2: a static assertion that fails */
_Static_assert(sizeof(int) == 3, "int has three bytes");
int main(void) { return 0; }
