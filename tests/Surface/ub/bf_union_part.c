/* The bits 2 and 3 are of both members (C17 6.5p2). */
union { struct { unsigned p : 2, a : 4; } u; struct { unsigned b : 4; } v; } w;
int main(void) { return (w.u.a = 1) + (w.v.b = 2); }
