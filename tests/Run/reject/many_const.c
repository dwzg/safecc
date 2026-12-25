/* The tenth parameter is const (C17 6.5.16p2, 6.3.2.1p1). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j, const int k) { k = 1; return k; }
int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9, 10); }
