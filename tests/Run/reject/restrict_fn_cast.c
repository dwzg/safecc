/* restrict on a pointer to a function (C17 6.7.3p2): in a type name */
static int g(int x) { return x; }
int main(void){ return ((int (*restrict)(int))g)(0); }
