/* X is a typedef name at file scope (C17 6.2.1p4, 6.5.16p2). */
typedef int x; int f(void) { extern int x; return x; } x y; int main(void) { x = 1; return y; }
