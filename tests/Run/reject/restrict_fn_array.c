/* restrict on a pointer to a function (C17 6.7.3p2): of the elements of an array */
static int g(int x) { return x; } int (*restrict p[2])(int) = { g, g };
int main(void){ return p[1](0); }
