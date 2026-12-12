/* C17 6.7.9p7: a designator for a member the structure has not */
struct s { int x; };
int main(void) { struct s v = {.y = 1}; return v.x; }
