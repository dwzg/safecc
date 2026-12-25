/* C17 6.6p9, 6.7.9p4: the address of an object of thread storage duration is no constant */
struct s { int a, b; }; _Thread_local struct s t; int *p = &t.b; int main(void) { return 0; }
