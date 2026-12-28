/* C17 6.5.2.2p6: the constant 0 is an int and no null pointer for a function
   that is defined with an identifier list */
int f(p) int *p; { return p == 0; }
int main(void) { return f(0); }
