/* C17 6.7.6.3p15: a parameter that points to a function with a parameter of type char is not compatible with one to a function without a prototype */
int f(int (*g)()); int f(int (*g)(char)); int main(void) { return 0; }
