/* The address of a member of a const structure a pointer points to,
   converted to a pointer to a type that is not const. */
struct s { int a; int b[3]; };
static const struct s k = {1, {2, 3, 4}};
static void set(int *p) { *p = 1; }
static void f(const struct s *p) { set((int *)&p->a); }
int main(void) { f(&k); return 0; }
