/* A long double converted to int, which does not have its integral part (C17
   6.3.1.4p1). */
int main(void) { long double d = 1e10L; int i = (int)d; return i & 1; }
