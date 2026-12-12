/* C17 6.7.2.1p13 (6.2.3): a member name used twice */
struct s { int x; char x; };
int main(void) { return 0; }
