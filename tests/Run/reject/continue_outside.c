/* C17 6.8.6.2p1: continue outside a loop */
int main(void) { switch (1) { default: continue; } return 0; }
