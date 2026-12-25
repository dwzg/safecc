/* the right operand changes the bit-field (C17 6.5p2, 6.5.16p3) */
struct s { unsigned f : 7; double d; };
int main(void) { struct s s = { 1 }; s.f *= (s.f = 2) + 0.5; return s.f; }
