/* C17 6.5.15p3: the second and third operands of ?: */
struct s { int x; };
int main(void) { struct s v = {1}; int i = 1; return (i ? v : i).x; }
