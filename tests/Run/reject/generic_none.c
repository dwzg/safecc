/* C17 6.5.1.1p2: no association is compatible and there is no default */
int main(void) { long l = 0; return _Generic(l, int: 1, char: 2); }
