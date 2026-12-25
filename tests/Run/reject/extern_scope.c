/* The scope of a declaration with extern in a block is the block (C17 6.2.1p4):
   g is not declared where it is used (6.5.1p2, footnote 91). */
int main(void) { { extern int g; g = 1; } return g; }
int g;
