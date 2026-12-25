/* A bit-field is modified where the index is computed, and may be the one that
   is assigned (C17 6.5p2). */
struct s { unsigned a : 9; int b; };
static struct s g[4];
int main(void) { g[g[1].a++].a = 1; return (int)g[0].a; }
