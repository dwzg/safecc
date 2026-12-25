/* restrict on a pointer to a function (C17 6.7.3p2): of a return type */
int (*restrict f(void))(int);
int main(void){ return 0; }
