/* restrict on a pointer to a function (C17 6.7.3p2): of a parameter */
int run(int (*restrict f)(int), int);
int main(void){ return 0; }
