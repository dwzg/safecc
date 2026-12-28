/* An identifier is an enumeration constant and a function that is not used (C17 6.7p4). */
enum { f }; int f(int a); int main(void) { return 0; }
