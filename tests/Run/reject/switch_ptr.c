/* C17 6.8.4.2p1: a controlling expression that is not an integer */
int main(void) { int x = 0; switch (&x) { default: return 0; } }
