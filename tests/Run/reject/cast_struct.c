/* C17 6.5.4p2: a cast to a structure type */
struct s { int x; };
int main(void) { int i = 1; struct s v = (struct s)i; return v.x; }
