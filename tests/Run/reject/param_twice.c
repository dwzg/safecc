/* C17 6.7p3: two parameters with one name */
static int f(int a, int a) { return a; }
int main(void) { return f(1, 2); }
