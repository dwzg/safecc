/* C17 6.8.4.2p1: the controlling expression of a switch has integer type. */
int main(void) { long double x = 1; switch (x) { default: return 0; } }
