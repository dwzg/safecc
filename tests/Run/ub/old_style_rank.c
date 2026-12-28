/* C17 6.5.2.2p6: a long for a parameter of type int, for a function that is
   defined with an identifier list, though a prototype would convert it */
int f(a) int a; { return a; }
int main(void) { long n = 3; return f(n); }
