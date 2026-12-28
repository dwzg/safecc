/* A call through a pointer converted to a type that is not compatible with that
   of the function (C17 6.3.2.3p8, 6.5.2.2p9). */
static int f(int x) { return x; }
int main(void) { return ((int (*)(long))f)(0); }
