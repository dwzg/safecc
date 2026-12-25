/* C17 6.2.1p7: the scope of an identifier begins after its declarator */
int main(void) { { later++; extern int later; } return 0; } int later;
