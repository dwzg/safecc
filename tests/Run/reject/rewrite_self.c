/* An identifier that is declared after the compound literal that names it (C17 6.2.1p7, 6.5.1p2). */
int *p = (int *)(int *[]){ q }; int *q; int main(void) { return 0; }
