/* C17 6.4.5p7: a program that modifies the array of a string literal is undefined */
int main(void) { int *p = L"ab"; p[0] = 'x'; return p[0]; }
