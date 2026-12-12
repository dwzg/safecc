/* C17 6.5.1.1p2: an association with an incomplete type */
struct s; int main(void) { return _Generic(0, struct s: 1, default: 3); }
