/* C17 6.7p4, 6.7.6.3p15: parameters that point to arrays of different sizes are not compatible */
int f(int (*a)[3]); int f(int (*a)[4]); int main(void) { return 0; }
