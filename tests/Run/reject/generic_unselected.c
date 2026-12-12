/* C17 6.5.3.2p2: the expressions that are not selected still obey the constraints */
int main(void) { int x = 0; return _Generic(x, int: 1, long: *x); }
