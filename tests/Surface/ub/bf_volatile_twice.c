/* Two accesses to one volatile bit-field (C17 5.1.2.3p2, 6.5p2). */
struct s { volatile unsigned a : 3, b : 3; } x;
int main(void) { return x.a + x.b + x.a; }
