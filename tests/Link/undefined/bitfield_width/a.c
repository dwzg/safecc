/* C17 6.2.7p1: corresponding bit-fields have the same widths. */
struct flags { unsigned a : 3, b : 5; };
extern struct flags fl;
int main(void) { return fl.a; }
