/* void is not the only parameter of a function that is only declared (C17 6.7.6.3p10). */
int f(void, ...); int main(void) { return 0; }
