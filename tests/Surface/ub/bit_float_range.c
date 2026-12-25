/* a value that the declared type does not have (C17 6.3.1.4p1) */
struct s { unsigned char f : 3; };
int main(void) { struct s s = { 1 }; s.f = 300.0; return s.f; }
