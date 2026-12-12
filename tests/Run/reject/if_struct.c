/* C17 6.8.4.1p1: a controlling expression that is not scalar */
struct s { int x; };
int main(void) { struct s v = {1}; if (v) return 1; return 0; }
