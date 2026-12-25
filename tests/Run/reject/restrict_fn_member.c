/* restrict on a pointer to a function (C17 6.7.3p2): of a member */
struct S { int (*restrict p)(int); };
int main(void){ return 0; }
