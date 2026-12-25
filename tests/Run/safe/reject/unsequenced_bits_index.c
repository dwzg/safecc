/* The index that finds the bit-field changes, and the right operand reads it
   (C17 6.5p2, 6.5.16p3). */
struct s { unsigned a : 9; int b; };
static struct s g[4];
int main(void) { int i = 0; g[i++].a = i; return i; }
