/* C17 6.7p3: a parameter declared again in the block of the function, whose scope it has (6.2.1p4) */
int f(int a) { typedef int a; a b = 1; return b; }
int main(void) { return f(0) - 1; }
