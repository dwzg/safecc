/* The value of a structure a member of which is not assigned
   (C17 6.3.2.1p2, 6.7.9p10). */
struct p { int x; int y; };
int main(void) { struct p a; struct p b; a.x = 1; b = a; return b.x; }
