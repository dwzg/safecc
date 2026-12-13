/* A structure assigned as a whole (C17 6.5.16.1p1): the profile takes the
   members one by one. */
struct p { int x; int y; };
int main(void) { struct p a = {1, 2}; struct p b; b = a; return b.x + b.y; }
