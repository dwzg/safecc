/* A block declares a function with another type than file scope (C17 6.7p4). */
int f(int a); int main(void) { long f(int a); return 0; }
