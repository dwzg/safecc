/* An identifier is a typedef name and a function that is not used (C17 6.7p3). */
typedef int f; int f(int a); int main(void) { return 0; }
