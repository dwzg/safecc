/* F is declared with parameters of two types (C17 6.7p4, 6.7.6.3p15). */
int f(int (*p)(int)); int f(int (*p)(long)); int main(void) { return 0; }
