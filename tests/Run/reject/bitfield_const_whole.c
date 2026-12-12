/* C17 6.5.16p2: a structure with a const bit-field is not assigned to */
struct s { const int b : 3; int c; } v, w; int main(void) { v = w; return 0; }
