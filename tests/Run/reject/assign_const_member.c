/* C17 6.5.16p2 (6.3.2.1p1): assignment to a structure with a const member */
struct s { const int x; };
int main(void) { struct s a = {1}, b = {2}; a = b; return a.x; }
