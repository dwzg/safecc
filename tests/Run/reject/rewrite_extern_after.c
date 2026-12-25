/* C17 6.2.1p4: the scope of the declaration ends with the inner block */
int main(void) { if (1) { extern int later; later++; } { return later; } } int later;
