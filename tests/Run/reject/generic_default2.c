/* C17 6.5.1.1p2: two default associations */
int main(void) { return _Generic(0, default: 1, int: 2, default: 3); }
