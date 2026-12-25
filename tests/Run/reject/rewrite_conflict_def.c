/* F is declared with parameters of two types (C17 6.7p4, 6.7.6.3p15). */
int f(const int p[][2]); int f(int p[][2]) { return p[0][0]; } int main(void) { return 0; }
