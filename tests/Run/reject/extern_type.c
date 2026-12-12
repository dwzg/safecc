/* C17 6.7p4: the declarations of an object have compatible types */
long x; int main(void) { extern int x; return x; }
