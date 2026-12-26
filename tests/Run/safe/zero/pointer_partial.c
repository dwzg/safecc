/* The address of a structure that is assigned in part only. */
/* zero: main: v */
/* status: 1 */
struct s { int a; int b[3]; };
static int get(const struct s *p) { return p->a; }
int main(void) { struct s v; v.a = 1; return get(&v); }
