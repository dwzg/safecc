/* C17 6.8.4.2p3: two default labels in one switch statement */
int main(void) { switch (1) { default: default: return 0; } }
