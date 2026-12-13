/* C17 6.7.6.2p6: array types of different sizes are not compatible. */
int a[4];
int g(void);
int main(void) { return a[0] + g(); }
