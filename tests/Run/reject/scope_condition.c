/* C17 6.8.4p3: the scope of a constant that a condition declares ends with the if statement */
int main(void) { if (sizeof(enum { A = 7 }) == 4) ; return A; }
