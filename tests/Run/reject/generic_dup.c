/* C17 6.5.1.1p2: two associations with compatible types */
int main(void) { return _Generic(0, int: 1, signed int: 2, default: 3); }
