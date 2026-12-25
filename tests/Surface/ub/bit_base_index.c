/* the index changes the bit-field that is stored (C17 6.5p2, 6.5.16p3) */
struct s { unsigned f : 13; };
static struct s a[8];
int main(void) { a[a[0].f++].f = 1; return a[0].f; }
