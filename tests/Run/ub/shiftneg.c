/* C17 6.5.7p4: a left shift of a negative value */
static int shl(int a, int n) { return a << n; }
int main(void) { return shl(-1, 1) != 0; }
