/* C17 6.7.2.1p5: a bit-field has an integer type. */
struct s { long double f : 8; };
int main(void) { return 0; }
