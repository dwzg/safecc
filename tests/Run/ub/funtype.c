/* C17 6.3.2.3p8: a call through a pointer to a function of another type */
static int f(int x) { return x; }
int main(void) { long (*g)(long) = (long (*)(long))f; return (int)g(1); }
