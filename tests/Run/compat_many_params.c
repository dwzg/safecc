/* C17 6.7.6.3p15, 6.5.2.2p9: compatible types also for a ninth parameter, called through a type that says less */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int (*p)[3]) { return a + i + (*p)[2]; }
int main(void) { int x[3] = {1,2,3}; int (*q)(int,int,int,int,int,int,int,int,int (*)[]) = f; return q(1,2,3,4,5,6,7,8,&x); }
