/* C17 6.5.2.3p1: a member that the structure has not */
struct s { int x; };
int main(void) { struct s v = {1}; return v.y; }
