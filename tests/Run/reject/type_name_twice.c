/* Two compatible types in a generic selection (C17 6.5.1.1p2). */
typedef int T; int main(void) { return _Generic(0, int (*)(T): 1, T (*)(int): 2, default: 0); }
