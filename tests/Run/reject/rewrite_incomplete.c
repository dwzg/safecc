/* A compound literal of an incomplete type (C17 6.5.2.5p1). */
struct inc; struct inc *p = &(struct inc){ 1 }; int main(void) { return 0; }
