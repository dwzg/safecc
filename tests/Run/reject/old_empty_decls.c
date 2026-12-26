/* C17 6.9.1p6: a declaration of a parameter that is not in the identifier list, which is empty */
int f() int a; { return 0; }
int main(void) { return f(); }
