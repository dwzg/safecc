/* C17 6.5.2.5p1: a compound literal of an incomplete type */
struct s; int main(void) { return sizeof (struct s){ 0 }; }
