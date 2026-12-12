/* C17 6.2.4p6: the lifetime of an object ends with its block */
int main(void) { int *p; { int x = 3; p = &x; } return *p; }
