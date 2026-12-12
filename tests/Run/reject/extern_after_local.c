/* C17 6.7p3: an identifier without linkage is declared once in a scope */
int main(void) { int x = 0; extern int x; return x; }
