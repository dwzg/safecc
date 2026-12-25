/* A parameter that is an array of arrays of unknown size, by a typedef name (C17 6.7.6.2p1). */
typedef int U[]; int f(U a[const 2]); int main(void) { return 0; }
