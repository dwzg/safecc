/* C17 6.7.6.2p1: type qualifiers in an array declarator only for a parameter */
typedef int T[const 2];
int main(void) { return 0; }
