/* C17 6.5.2.2p6: -1 is no value of unsigned int, and without a prototype it is
   not converted */
int low(u) unsigned u; { return (int)(u & 15); }
int main(void) { int n = 1; return low(n - 2); }
