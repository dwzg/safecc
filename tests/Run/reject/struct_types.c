/* C17 6.5.16.1p1: structures of different types */
struct a { int x; }; struct b { int x; };
int main(void) { struct a p = {1}; struct b q; q = p; return q.x; }
