/* The assignment of the structure stores the bit-field too (C17 6.5p2). */
struct s { unsigned a : 3, b : 3; } x, z;
int main(void) { return (x = z).a + (x.b = 2); }
