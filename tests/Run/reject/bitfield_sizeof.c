/* C17 6.5.3.4p1: sizeof is not applied to a bit-field */
struct s { int b : 3; } v; int main(void) { return sizeof v.b; }
