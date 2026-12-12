/* C17 6.7.2.1p4: the width is at most that of the type, 1 for _Bool */
struct s { _Bool b : 2; } v; int main(void) { return v.b; }
