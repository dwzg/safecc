/* C17 6.8.4.2p3: two case labels with the same value */
int main(void) { switch (1) { case 1: case 2 - 1: return 0; } return 1; }
