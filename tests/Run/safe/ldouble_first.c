/* The least program with a long double: a constant, a product and a
   conversion to int (C17 6.3.1.4p1). */
int main(void) { long double d = 1.5; return (int)(d * 2); }
