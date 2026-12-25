/* the right operand reads what the left one changes (C17 6.5p2, 6.5.16p3) */
struct s { unsigned f : 13; };
static struct s a[8];
int main(void) { unsigned i = 1; a[i++].f = i; return a[1].f; }
