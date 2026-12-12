/* C17 6.7.2.2p2: an enumeration constant that is not representable as an int */
enum e { BIG = 2147483648 };
int main(void) { return 0; }
