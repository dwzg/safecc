/* A member of a union read where only another member was stored, and
   the bytes it reads were never written (C17 6.3.2.1p2, 6.7.9p10). */
struct s { int a; int b; };
union u { struct s s; int x; };
int main(void) { union u v; v.x = 4; return v.s.b; }
