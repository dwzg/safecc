/* C17 6.5.2.2p2: an argument that is not converted to the parameter type */
struct s { int x; };
static int f(int a) { return a; }
int main(void) { struct s v = {1}; return f(v); }
