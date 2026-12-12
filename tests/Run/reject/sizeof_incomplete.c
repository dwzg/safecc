/* C17 6.5.3.4p1: sizeof an incomplete type */
struct s;
int main(void) { return sizeof(struct s) != 0; }
