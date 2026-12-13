/* A member of a structure of automatic storage duration read before it is
   assigned (C17 6.2.4p6, 6.3.2.1p2). */
struct p { int x; int y; };
int main(void) { struct p a; a.x = 1; return a.x + a.y; }
