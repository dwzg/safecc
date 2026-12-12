/* C17 6.5.2.3p1: no member of that name, not in an anonymous structure either */
struct s { int a; struct { int b; }; }; int main(void) { struct s s = { 0 }; return s.c; }
