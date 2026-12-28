/* C17 6.5.2.2p6, 6.7.6.1p2: int * and const int * are not compatible, and the
   exception for pointers without a prototype is for character types and void */
int first(p) const int *p; { return *p; }
int main(void) { int a[2] = { 3, 4 }; return first(a); }
