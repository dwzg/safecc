/* C17 6.5.2.2p6: a value of unsigned int that int does not have */
int neg(n) int n; { return n < 0; }
int main(void) { return neg(2147483648u); }
