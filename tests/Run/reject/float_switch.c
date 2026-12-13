/* C17 6.8.4.2p1: the controlling expression of a switch has integer type */
int main(void) { double d = 1; switch (d) { case 1: return 1; } return 0; }
