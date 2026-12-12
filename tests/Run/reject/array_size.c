/* C17 6.7.6.2p1: an array of zero elements */
int main(void) { int a[0]; return sizeof a != 0; }
