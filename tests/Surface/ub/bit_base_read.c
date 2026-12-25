/* the index changes the bit-field that is read (C17 6.5p2) */
struct s { unsigned f : 13; };
static struct s a[8];
int main(void) { return a[a[0].f++].f; }
