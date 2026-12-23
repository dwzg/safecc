/* Two bit-fields are two objects, so assigning both in one expression is
   defined (C17 6.5p2, 6.5.16p3). The semantics records the accesses by bytes,
   and these two share one. */
struct s { unsigned a : 3, b : 3; } s;
int main(void) { s.a = s.b = 5; return s.a - s.b; }
